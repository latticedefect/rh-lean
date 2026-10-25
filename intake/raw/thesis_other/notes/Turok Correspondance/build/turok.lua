-- turok.lua — pandoc filter for 4_writeup_for_turok.md → LaTeX
--
-- The write-up carries its mathematics in markdown code spans (`φ^{2n}`),
-- 2854 of them. Pandoc's default renders those \texttt, which is wrong for
-- every one that is maths. This filter sends code spans to inline maths,
-- keeping verbatim only the spans that are genuinely files, paths or calls.
--
-- Also: combining accents and ✓ have no glyph in the maths font, and the
-- author writes fixed points as `κ*`; all three are rewritten to TeX here.

------------------------------------------------------------------ verbatim set

-- Spans that must stay \texttt. Matched as Lua patterns against the span.
local VERBATIM_PATTERNS = {
  '%.sage', '%.py$', '%.gp$', '%.lean', '%.md$', '%.txt',   -- file extensions
  '^%d%d_%a[%w_]*/sage/',                                   -- thesis receipts
  '^notebooks/', '^_out/', '^fresh_start/', '^turok_send/', -- known directories
  '^sage ',                                                 -- shell invocation
  '^BrandtModule',                                          -- Sage constructors
  '%.%a[%w_]*%(%)',                                         -- .lseries()
  '^%a[%w]*_[%w_]*%(%)',                                    -- rational_part()
}

-- Bare identifiers that are software names, not mathematics.
local VERBATIM_EXACT = {
  ['algdep'] = true, ['lfunmf'] = true, ['lfuntwist'] = true,
  ['mfpetersson'] = true, ['mfkohneneigenbasis'] = true,
  ['no_zeros_outside_of_no_zeros_inside'] = true,
  ['zeros_on_unit_circle'] = true, ['notebooks/'] = true, ['_out/'] = true,
}

local function is_verbatim(s)
  if VERBATIM_EXACT[s] then return true end
  for _, p in ipairs(VERBATIM_PATTERNS) do
    if s:find(p) then return true end
  end
  return false
end

------------------------------------------------------------------ maths repair

-- Operator names, longest first so `cosh` is not eaten by `cos`.
local OPS = {
  'arccos','arctan','charpoly','genus','cosh','sinh','sign','rank','Norm',
  'Stab','disc','Reg','Ric','Aut','End','Der','det','dim','log','exp','cos',
  'sin','tan','sec','cot','max','min','deg','ord','gcd','lcm','Tr','tr','Re','Im',
}

-- Identifiers that look like maths but are software; keep them upright.
local OPSET = {}
for _, o in ipairs(OPS) do OPSET[o] = true end

local CODE_WORDS = { 'hecke_matrix', 'vanishes_at_1', 'rational_part', 'lseries' }

-- The source spells several maths symbols with precomposed Latin letters:
-- ħ is U+0127 (a letter), not U+210F; ĥ, ā, ẽ likewise. unicode-math sends
-- those to math italic, which has no such glyph, so name them properly.
local LETTER_AS_MATH = {
  ['ħ'] = '\\hbar ', ['ĥ'] = '\\hat{h}', ['ā'] = '\\bar{a}',
  ['ū'] = '\\bar{u}', ['ẽ'] = '\\tilde{e}', ['Ш'] = '\\Sha ',
  ['ä'] = '\\ddot{a}',   -- Friedmann acceleration, not an a-umlaut
}

local ACCENT = {  -- UTF-8 for U+0302 / U+0303 / U+0304
  ['\204\130'] = 'hat', ['\204\131'] = 'tilde', ['\204\132'] = 'bar',
}

-- Walk the maths string by codepoint. Four repairs happen here:
--   √x            → \sqrt{x}   (U+221A is \surd: a glyph, with no argument
--                               and no vinculum, so `√5` renders detached)
--   ħ ĥ ā ū ẽ ä   → the real commands (see LETTER_AS_MATH)
--   base + U+0304 → \bar{base}, and likewise circumflex and tilde
--   κ*            → κ^{*}, while the free product `ℤ/4 *_{ℤ/2} ℤ/6` is left
local function chars(s)
  local t = {}
  for _, cp in utf8.codes(s) do t[#t + 1] = utf8.char(cp) end
  return t
end

local function is_word_char(ch)
  if ch:match('^[%w]$') then return true end
  local cp = utf8.codepoint(ch)
  if cp >= 0x0370 and cp <= 0x03FF then return true end   -- Greek
  if cp >= 0x2070 and cp <= 0x209F then return true end   -- super/subscripts
  return false
end

local function walk(s)
  local t, out, prev, i = chars(s), {}, nil, 1
  local braces = {}          -- per '{': true = a set brace, print it
  while i <= #t do
    local ch = t[i]
    if ch == '√' then
      local j, arg = i + 1, {}
      if t[j] == '(' then                       -- √(...) : balanced group
        local depth, k = 0, j
        while k <= #t do
          if t[k] == '(' then depth = depth + 1
          elseif t[k] == ')' then depth = depth - 1 end
          if depth == 0 then break end
          if k > j then arg[#arg + 1] = t[k] end
          k = k + 1
        end
        j = k + 1
      elseif t[j] == '|' then                   -- √|D|
        arg[#arg + 1] = '|'
        local k = j + 1
        while k <= #t and t[k] ~= '|' do arg[#arg + 1] = t[k]; k = k + 1 end
        arg[#arg + 1] = '|'
        j = k + 1
      else                                      -- √5, √q, √−167
        if t[j] == '−' or t[j] == '-' then arg[#arg + 1] = t[j]; j = j + 1 end
        while j <= #t and is_word_char(t[j]) do arg[#arg + 1] = t[j]; j = j + 1 end
      end
      out[#out + 1] = '\\sqrt{' .. table.concat(arg) .. '}'
      prev, i = '}', j
    elseif (ch == '_' or ch == '^') and t[i + 1] and t[i + 1] ~= '{' then
      local j, arg = i + 1, {}
      if t[j] == '−' or t[j] == '-' or t[j] == '+' then arg[#arg + 1] = t[j]; j = j + 1 end
      while j <= #t and is_word_char(t[j]) do arg[#arg + 1] = t[j]; j = j + 1 end
      if #arg > 1 then
        out[#out + 1] = ch .. '{' .. table.concat(arg) .. '}'
        prev, i = '}', j
      else
        out[#out + 1] = ch; prev, i = ch, i + 1
      end
    elseif LETTER_AS_MATH[ch] then
      out[#out + 1] = LETTER_AS_MATH[ch]; prev, i = ch, i + 1
    elseif ACCENT[ch] then
      if #out > 0 then out[#out] = '\\' .. ACCENT[ch] .. '{' .. out[#out] .. '}' end
      prev, i = nil, i + 1
    elseif ch == '{' then
      local set = not (prev == '^' or prev == '_')
      braces[#braces + 1] = set
      out[#out + 1] = set and '\\{' or '{'
      prev, i = ch, i + 1
    elseif ch == '}' then
      out[#out + 1] = table.remove(braces) and '\\}' or '}'
      prev, i = ch, i + 1
    elseif ch == '*' and prev and prev ~= ' ' then
      out[#out + 1] = '^{*}'; prev, i = ch, i + 1
    else
      out[#out + 1] = ch; prev, i = ch, i + 1
    end
  end
  return table.concat(out)
end

local function mathify(s)
  s = s:gsub('\\|', '|')          -- markdown table escape, now inside maths
  s = s:gsub('%%', '\\%%')         -- percent must be escaped in TeX
  s = s:gsub('#', '\\#')

  -- walk() runs FIRST, on raw text: it decides which braces are set braces by
  -- looking at the character before them, so it must not see the braces that
  -- \operatorname{} and \texttt{} introduce below.
  local held = {}
  for n, w in ipairs(CODE_WORDS) do
    if s:find(w, 1, true) then
      local token = 'QQHOLD' .. string.char(64 + n) .. 'QQ'
      held[token] = '\\texttt{' .. (w:gsub('_', '\\_')) .. '}'
      s = s:gsub(w, token)
    end
  end

  s = walk(s)

  -- Match whole letter-runs, so `tri` is not read as `tr` and `cosh` is not
  -- read as `cos`. In a sub/superscript the name must be \mathrm inside
  -- braces: `a_\operatorname{min}` makes TeX grab the macro, not its argument.
  s = s:gsub('()(%a+)', function(pos, w)
    if not OPSET[w] then return nil end
    local prev = s:sub(pos - 1, pos - 1)
    if prev == '\\' then return nil end            -- already part of a macro
    if prev == '_' or prev == '^' then
      return '{\\mathrm{' .. w .. '}}'
    end
    if prev == '{' and s:sub(pos - 2, pos - 2):match('[_^]') then
      return '{\\mathrm{' .. w .. '}}'
    end
    return '\\operatorname{' .. w .. '}'
  end)
  for token, repl in pairs(held) do s = s:gsub(token, repl) end
  return s
end

----------------------------------------------------------------------- filter

function Code(el)
  if is_verbatim(el.text) then return nil end          -- leave as \texttt
  return pandoc.Math('InlineMath', mathify(el.text))
end

function RawInline(el)
  if el.format == 'html' then
    local identifier = el.text:match('^<a id="([%w_-]+)">')
    if identifier then
      return pandoc.RawInline('latex', '\\phantomsection\\label{' .. identifier .. '}')
    end
  end
end

function Image(el)
  local vector = el.src:gsub('^figures/(.-)%.png$', 'figures/output/pdf/%1.pdf')
  if vector ~= el.src then
    el.src = vector
    el.attributes.width = '100%'
    el.attributes.height = '66%'
    return el
  end
end

function Blocks(blocks)
  local result = pandoc.List()
  local index = 1
  while index <= #blocks do
    local block = blocks[index]
    local caption = blocks[index + 1]
    if block.t == 'Figure' and caption and caption.t == 'Para'
       and pandoc.utils.stringify(caption):match('^Figure %d+%.') then
      result:insert(pandoc.RawBlock('latex', '\\begin{figure}[htbp]\\centering'))
      result:extend(block.content)
      result:insert(pandoc.RawBlock('latex', '\\par\\smallskip\\begin{minipage}{\\linewidth}\\small'))
      result:insert(caption)
      result:insert(pandoc.RawBlock('latex', '\\end{minipage}\\end{figure}'))
      index = index + 2
    else
      result:insert(block)
      index = index + 1
    end
  end
  return result
end

-- Prose carries bare maths too: 193 Greek / blackboard / operator characters
-- sit outside any code span ("the gauge group, α in three layers"). In text
-- mode TeX has no meaning for those and stops with "Missing $ inserted", so
-- each run of them is wrapped here. ✓ has no glyph at all; \checkmark does.
local function needs_math(cp)
  if cp < 0x80 then return false end
  if cp == 0x2014 or cp == 0x2013 or cp == 0x2026        -- — – …
     or cp == 0x00A7 or cp == 0x00B0                     -- § °
     or cp == 0x2018 or cp == 0x2019
     or cp == 0x201C or cp == 0x201D
     or cp == 0x2713 then return false end               -- ✓, handled below
  if cp == 0x00A0 or cp == 0x202F then return false end  -- non-breaking spaces
  if cp >= 0x2000 and cp <= 0x200B then return false end -- the space block
  if cp == 0x0127 then return true end                   -- ħ
  if cp == 0x00D7 or cp == 0x00F7 then return true end   -- × ÷ sit inside the
  if cp >= 0x00C0 and cp <= 0x024F then return false end -- accented-Latin block
  if cp == 0x0428 then return true end                   -- Ш
  if cp >= 0x0400 and cp <= 0x04FF then return false end
  return true
end

function Str(el)
  local out, run, buf = {}, {}, {}
  local function flush_text()
    if #buf > 0 then out[#out + 1] = pandoc.Str(table.concat(buf)); buf = {} end
  end
  local function flush_math()
    if #run > 0 then
      out[#out + 1] = pandoc.Math('InlineMath', table.concat(run)); run = {}
    end
  end
  local any = false
  for _, cp in utf8.codes(el.text) do
    local ch = utf8.char(cp)
    if cp == 0x2713 then
      flush_math(); flush_text()
      out[#out + 1] = pandoc.Math('InlineMath', '✓'); any = true
    elseif needs_math(cp) then
      flush_text(); run[#run + 1] = (LETTER_AS_MATH[ch] or ch); any = true
    else
      flush_math(); buf[#buf + 1] = ch
    end
  end
  flush_math(); flush_text()
  if not any then return nil end
  return out
end

-- Tier markers **[C]**, **[T]**, **[I]**, **[open]** … are metadata, not
-- emphasis: 472 of them. Set them apart so the prose reads cleanly.
function Strong(el)
  local plain = pandoc.utils.stringify(el)
  if plain:match('^%[.*%]$') then
    if #plain <= 24 then
      return { pandoc.RawInline('latex', '\\mbox{\\tier{'), pandoc.Span(el.content),
               pandoc.RawInline('latex', '}}') }
    end
    return { pandoc.RawInline('latex', '\\tier{'), pandoc.Span(el.content),
             pandoc.RawInline('latex', '}') }
  end
  return nil
end
