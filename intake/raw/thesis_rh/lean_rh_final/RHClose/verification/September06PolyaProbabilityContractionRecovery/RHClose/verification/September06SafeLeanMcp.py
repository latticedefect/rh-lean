"""Run actual installed Lean MCP tools in a bounded, short-lived stdio session.

One normal document plus one serial verification scratch document: at most two
Lean file workers. No other proof process may run concurrently. The task-local
Lake guard disables setup-file rebuilds and supplies -j2 -M4096 by default.
An explicitly authorized heavy-import check can select --memory-mb 6144.
Only diagnostics/verify are exposed; each request and its raw response is saved.
Use the Python interpreter from the installed lean-lsp-mcp environment.
"""
import argparse
import asyncio
import hashlib
import json
import os
from pathlib import Path
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[2]
GUARD = Path(__file__).resolve().parent / 'safe-lean-bin'
ALLOWED = {'lean_diagnostic_messages', 'lean_verify'}
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def require_complete_success(name, raw):
    """A successful transport alone is not proof-verification success."""
    if raw.get('isError', raw.get('is_error', False)):
        raise RuntimeError('MCP returned an error; raw result saved')
    structured = raw.get('structuredContent')
    if not isinstance(structured, dict):
        raise RuntimeError('MCP returned no structured verification result')
    if name == 'lean_diagnostic_messages':
        result = structured.get('result', {})
        if (result.get('success') is not True or result.get('partial') is not False
                or result.get('timed_out') is not False
                or result.get('failed_dependencies') != []
                or any(item.get('severity') != 'info' for item in result.get('items', []))):
            raise RuntimeError('Diagnostics were incomplete or contained errors/warnings')
    else:
        axioms = structured.get('axioms')
        if (not isinstance(axioms, list) or not set(axioms) <= STANDARD_AXIOMS
                or structured.get('warnings') != []):
            raise RuntimeError('Missing axiom output, nonstandard axioms, or verification warnings')

async def run(args):
    env = dict(os.environ)
    env.update(LEAN_PROJECT_PATH=str(ROOT), LEAN_LSP_MAX_OPEN_FILES='1',
               LEAN_MCP_SCRATCH_SLOTS='1', LEAN_NUM_THREADS='2',
               RH_SAFE_LEAN_MEMORY_MB=str(args.memory_mb),
               LEAN_LOG_LEVEL='ERROR', LEAN_REPL='false',
               LEAN_MCP_PREWARM_FILES='', LAKE_NO_CACHE='true')
    env['PATH'] = str(GUARD) + os.pathsep + env.get('PATH', '')
    stderr_path = None
    if args.output:
        stderr_path = Path(args.output).resolve().with_suffix('.lean-stderr.log')
        stderr_path.relative_to(GUARD.parent)
        stderr_path.write_text('')
        env['RH_SAFE_LEAN_STDERR'] = str(stderr_path)
    requests = [] if args.check_only else json.loads(Path(args.requests).read_text())
    for req in requests:
        if req['name'] not in ALLOWED:
            raise ValueError('Only bounded diagnostics and verification calls are allowed')
        source = Path(req['arguments']['file_path']).resolve()
        source.relative_to(ROOT)
        if not source.is_file():
            raise FileNotFoundError(source)
    params = StdioServerParameters(command=sys.executable,
                                  args=['-m', 'lean_lsp_mcp'], env=env, cwd=str(ROOT))
    receipt = {'transport': 'actual lean-lsp-mcp over MCP stdio',
               'max_normal_file_workers': 1, 'max_serial_scratch_workers': 1,
               'lean_threads_per_process': 2, 'lean_memory_limit_mb': args.memory_mb,
               'dependency_builds_disabled': True,
               'lean_stderr_log': str(stderr_path) if stderr_path else None,
               'requests': []}
    async with stdio_client(params) as (read, write):
        async with ClientSession(read, write, read_timeout_seconds=180) as session:
            await session.initialize()
            available = {t.name for t in (await session.list_tools()).tools}
            assert ALLOWED <= available
            if args.check_only:
                print(json.dumps({'MCP_initialized': True, 'tools_available': sorted(ALLOWED),
                                  'Lean_elaboration_started': False}), flush=True)
            for req in requests:
                source = Path(req['arguments']['file_path']).resolve()
                digest = hashlib.sha256(source.read_bytes()).hexdigest()
                print('MCP ' + req['name'] + ' ' + req['arguments'].get('theorem_name', source.name), flush=True)
                result = await asyncio.wait_for(session.call_tool(req['name'], req['arguments']), 180)
                raw = result.model_dump(mode='json', by_alias=True)
                receipt['requests'].append({'request': req, 'source_sha256': digest, 'response': raw})
                if args.output:
                    Path(args.output).write_text(json.dumps(receipt, indent=2) + '\n')
                print(json.dumps(raw), flush=True)
                require_complete_success(req['name'], raw)
    return receipt

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--requests')
    parser.add_argument('--output')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--memory-mb', type=int, choices=(4096, 6144), default=4096)
    args = parser.parse_args()
    if not args.check_only and (not args.requests or not args.output):
        parser.error('--requests and --output are required unless --check-only')
    asyncio.run(run(args))
