#!/usr/bin/env python3
"""scripts/viewer.py — write dag/viewer/index.html, a self-contained clickable view of the proof DAG.

Reads dag/routes.jsonl (`lake env lean scripts/routes.lean`), dag/graph.jsonl (`lake env lean scripts/graph.lean`) and
dag/nodes.yaml (registry prose only). Status (open / sealed / live / door / used by) comes only from the two Lean files;
nodes.yaml contributes the plain-English line, never a status. No library: the page is HTML, CSS and JS inline.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)


def read_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def parse_nodes_yaml(path):
    """The subset of YAML that dag/nodes.yaml uses: a list of maps with plain, double-quoted (JSON-compatible) and
    folded/literal block scalars."""
    entries, cur, block, buf = [], None, None, []

    def flush():
        nonlocal block, buf
        if block and cur is not None:
            k, style = block
            lines = buf[:]
            while lines and not lines[-1].strip():
                lines.pop()
            if style.startswith('|'):
                cur[k] = '\n'.join(lines)
            else:
                out, para = [], []
                for ln in lines:
                    if ln.strip():
                        para.append(ln.strip())
                    else:
                        out.append(' '.join(para)); para = []
                out.append(' '.join(para))
                cur[k] = '\n'.join(out)
        block, buf = None, []

    def scalar(v):
        v = v.strip()
        if v.startswith('"'):
            try:
                return json.loads(v)
            except Exception:
                return v.strip('"')
        if v.startswith("'") and v.endswith("'"):
            return v[1:-1].replace("''", "'")
        return v

    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line.startswith('  - '):
                flush()
                cur = {}
                entries.append(cur)
                line = '    ' + line[4:]
            if cur is None:
                continue
            if block and (line.startswith('      ') or not line.strip()):
                buf.append(line[6:])
                continue
            m = re.match(r'^    ([A-Za-z_]+):(?: (.*))?$', line)
            if m:
                flush()
                k, v = m.group(1), (m.group(2) or '')
                if v.strip() in ('>-', '>', '|', '|-', '>+', '|+'):
                    block = (k, v.strip())
                else:
                    cur[k] = scalar(v)
        flush()
    return entries


BOILER = re.compile(r'^No source docstring;.*$')


def prose_of(stmt):
    """Split a registry statement into (plain-English prose, route line); drop the Lean echo and boilerplate."""
    if not stmt:
        return '', ''
    s = stmt.strip()
    m = re.match(r'^Lean statement:\s*`(.*?)`\.?\s*(.*)$', s, re.S)
    if m:
        s = m.group(2).strip()
    route = ''
    m = re.search(r'(?:^|\s)Route:\s*(.*)$', s, re.S)
    if m:
        route = m.group(1).strip()
        s = s[:m.start()].strip()
    if BOILER.match(s):
        s = ''
    return s, route

# ---------------------------------------------------------------------------------------------------------------
# AREA TABLE — one explicit, reviewable map: Lean namespace prefix -> area of mathematics. Deterministic: a statement
# gets the area of the LONGEST dotted prefix of its namespace listed here (for statements in the anonymous namespace,
# the key '[anonymous]'); anything unmatched is "Other". Tune this table, not the matching code. The area is a reading
# aid derived from the name alone; it carries no status. Order of AREAS fixes legend order and colour.
# ---------------------------------------------------------------------------------------------------------------
AREAS = [
    'Zeta and xi, analytic',
    'Explicit formula and Weil positivity',
    'Jensen-Polya, de Bruijn-Newman, Lee-Yang',
    'Spectral: Connes, Berry-Keating, Ruelle',
    'Brandt, quaternion and Hecke',
    'Modular forms, CM and FLT data',
    'Hodge, Gram and Krein-Langer',
    'Zero counting, Hardy and argument principle',
    'Special functions: digamma, Bessel, theta',
    'Curves, triangle groups, E8 and lattices',
    'Doors, hubs and reductions',
    'Computation certificates',
]
OTHER = 'Other'
AREA_OF_PREFIX = {
    'RH.PhaseIndependence': 0,
    'RH.OpenAIERH': 0, 'OAI': 0, 'RH.TwinGoldFqt': 9,
    'RH.OverlapGap': 1,
    'RH.GroundExists': 1,
    'RH.CodeHodge': 6, 'RH.HammingHodge': 6, 'RH.TwoSheets': 6, 'RH.GoldenCodes': 6,
    # zeta and xi, analytic
    '[anonymous]': 0, 'RH.Thesis.Xi': 0, 'RH.Thesis.Reflection': 0, 'RH.Thesis.MoebiusDoor': 0, 'RH.Euler': 0,
    'RH.Collab': 0, 'RH.DeepRH': 0, 'RH.Hurwitz': 0, 'RH.Thesis.EvenGround': 0, 'RH.Thesis.Golden': 0,
    'RH.Thesis.GoldenFive': 0, 'RH.Thesis.GoldenNotEventually': 0, 'RH.Thesis.GoldenHighFreq': 0,
    'RH.Thesis.GoldenKernel': 0,
    # explicit formula and Weil positivity
    'RH.Hammer.WeilCohnElkies': 1, 'RH.Bootstrap': 1, 'RH.WeilParity': 1, 'RH.WeilWindow': 1, 'RH.WeilCS': 1, 'RH.LocalWeil': 1,
    'RH.ConnectWeil': 1, 'RH.Bet': 1, 'RH.Paths': 1, 'RH.FreeItems': 1, 'RH.Thesis.Throat': 1,
    'RH.Thesis.Base': 1, 'RH.Thesis.LevyEnergy': 1, 'RH.Thesis.Transfer': 1, 'RH.Thesis.PhotonFree': 1,
    'RH.Thesis.Fib': 1, 'RH.Thesis.BanachWiden': 1, 'RH.Thesis.CasimirMoments': 1, 'RH.PhotonRenorm': 1,
    'RH.PhotonSector': 1, 'RH.Bridge': 1, 'RH.P2M': 1, 'RH.LPMargin': 1, 'RH.ArchEnclosure': 1, 'RH.Window': 1,
    'RH.Wire': 1, 'RH.Wiring': 1, 'RH.Stitch': 1, 'RH.WidenCoreAttempt': 1,
    'RH.Door1': 6, 'RH.Door2': 6, 'RH.Door3': 2, 'RH.Door4': 10, 'RH.BlowupReader': 3, 'RH.Hammer.WidenHammer': 1, 'RH.Hammer.WidenTwoTail': 1,
    'RH.Hammer.WidenTwo': 1, 'RH.Hammer.WidenEps': 1, 'RH.Hammer.WidenKernelNoGo': 1, 'RH.Hammer.WidenTwoQ': 1,
    'RH.Hammer.GaussBoundary': 1, 'RH.Hammer.PacketFlip': 1, 'RH.WLevel': 1, 'RH.WalkAngle': 1,
    'RH.Thesis.CasimirMomentPair': 1, 'RH.Thesis.PhotonSplit': 1,
    # Jensen-Polya, de Bruijn-Newman, Lee-Yang
    'RH.Hammer.JensenClosed': 2, 'RH.Hammer.DeBruijnWired': 2, 'RH.Hammer.GalerkinStep': 2,
    'RH.DoorDeBruijn': 2, 'RH.Thesis.Polya': 2, 'RH.JHCollapse': 2, 'RH.ConnectLeeYang': 2, 'RH.LeeYangPrimes': 2,
    'RH.LeeYangHurwitz': 2, 'RH.Plans': 2, 'RH.Hammer.StripCS': 2, 'RH.Hammer.ResonanceStrip': 2, 'RH.Thesis.DeBruijnBudget': 2,
    # spectral
    'RH.ConnesVS': 3, 'RH.Ruelle': 3, 'RH.ConnectRuelle': 3, 'RH.BerryKeating': 3, 'RH.HilbertPolya': 3,
    'RH.Thesis.CC': 3, 'RH.Thesis.GraphCasimir': 3, 'RH.GraphRH': 3, 'RH.LaxMilgram': 3, 'RH.ScatteringChannel': 3,
    'RH.SquareWave': 3,
    # Brandt, quaternion, Hecke
    'RH.BrandtTower': 4, 'RH.BrandtProbe': 4, 'RH.ColourCells': 4, 'RH.Connect.BrandtGolden': 4, 'RH.Connect.BrandtCharpoly': 4,
    'RH.FillM8.BrandtCert': 4, 'RH.EsTower': 4, 'RH.Hum167': 4, 'RH.Span': 4, 'RH.Thesis.PackingMass': 4,
    'RH.Thesis.PackingMine': 4, 'RH.Thesis.RicciBrandt167': 4, 'RH.RicciHorth': 4, 'RH.Connect.Octavians': 4, 'RH.Shot': 4,
    'RH.Companion': 4, 'RH.Ostmann': 4, 'RH.Thesis.HeckeLOperator': 4, 'RH.Thesis.Bridge167': 4,
    # modular forms, CM, FLT data
    'RH.FLTLaws': 5, 'RH.Thesis.FLT167': 5, 'RH.Thesis.Ricci': 5, 'RH.Thesis.Ramanujan167': 5,
    'RH.Thesis.FrobeniusTrace': 5, 'RH.CMStrip': 5, 'RH.CMPoints': 5, 'RH.CMWindow': 5, 'RH.Doubling': 5,
    'RH.LadderRing': 5, 'RH.Connect.CoxeterFrobenius': 5, 'RH.Connect.E8Arithmetic': 5, 'RH.CFSG': 5,
    'RH.Thesis.Ramanujan': 5, 'RH.LeechLock': 5,
    # Hodge, Gram, Krein-Langer
    'RH.Hodge': 6, 'RH.NaturalHodge': 6, 'RH.E8Hodge': 6, 'RH.HodgeRealisation': 6, 'RH.PencilGaps': 6,
    'RH.WilsonPencil': 6, 'RH.KreinLanger': 6, 'RH.NaturalOfMeasure': 6, 'RH.Flips': 1, 'RH.DualCancel': 6,
    'RH.SymmetricLevels': 6, 'RH.DimensionCollapse': 6, 'RH.MaximalLam1': 4,
    # zero counting, Hardy, argument principle
    'RH.Counting': 7, 'RH.Hardy': 7, 'RH.LineCount': 7, 'RH.ArgumentPrinciple': 7, 'RH.StepanovChase': 7, 'RH.CoinDoor': 7,
    # special functions
    'RH.Bessel': 8, 'RH.DigammaSeries': 8, 'RH.GoldenDigamma': 8, 'RH.GhostDigamma': 8, 'RH.Screw': 8,
    'RH.Theta': 8, 'RH.Mellin': 8,
    # curves, triangle groups, E8 and lattices
    'RH.RHCurves': 9, 'RH.FFVonKoch': 9, 'RH.Rank16Holonomy': 9, 'RH.ExchangeCoupling': 9, 'RH.FFLefschetz': 9, 'RH.FFFrobenius': 9, 'RH.FFCurves': 9, 'RH.FFWire': 9, 'RH.FFAllCurves': 9, 'RH.TriangleFamily': 9, 'RH.TriangleGeometric': 9, 'RH.Connect.E8Fold': 9, 'RH.Connect.H4Fold': 9, 'RH.HopfE8': 9, 'RH.GluedGenus': 9, 'RH.ShtukaRungs': 9, 'RH.ShtukaFamily': 9, 'Alpoge': 0, 'RH.AlpogeStatements': 0, 'RH.RhoDelta': 9,
    'RH.FoldOrbits': 9, 'RH.SheetSwap': 9, 'RH.Golden': 9, 'RH.GoldenFold': 9, 'GoldenIcosian': 9, 'RH.Horn': 9,
    'RH.HornWick': 9, 'RH.DLadder': 9, 'RH.DLadderMap': 9, 'RH.JitterbugStates': 9, 'RH.Connect.OrderLadder': 9, 'RH.E8Absorption': 9,
    'RH.Thesis.RHCurves': 9, 'RH.Thesis.Ihara': 9, 'RH.AttackCurves': 9, 'RH.RiemannRochAttack': 9, 'RH.SCount': 9, 
    # doors, hubs and reductions
    'RH.Hub': 10, 'RH.DoorCascade': 10, 'RH.CascadeBridge': 10,
    # computation certificates
    'RH.FillM8': 11, 'Thermo47': 11, 'RH.LineCount.Cert': 11, 'RH.Thesis.Cert41': 11, 'RH.Thesis.Cert83': 11,
    # added 2026-11-14: the namespaces of 2026-11-07 … 11-14 (sealed units 48–60 and the intake modules), which sat in Other
    # zeta and xi, analytic: the fold rungs and their primes, the golden residue
    'RH.RungRoute': 0, 'RH.EisensteinPoint': 0, 'RH.PrimePath': 0, 'RH.FoldStepChase': 0, 'RH.GoldenResidue': 0,
    'RH.Thesis.SigmaLocalization': 0, 'NumberField': 0, 'IntervalIntegrable': 0,
    'RH.OneSided': 0, 'RH.VonKoch': 0, 'RH.Remark': 0, 'RH.ForcedSums': 0, 'RH.LevelJoin': 0, 'RH.LatchClose': 0, 'RH.GzBar': 0, 'RH.TailsLandau': 0, 'RH.GzCheb': 0, 'RH.FamilyW3': 0, 'RH.GoldenRungs': 0, 'RH.AlpoSkeleton': 0, 'RH.AlpoTopShape': 0, 'RH.AlpoTopKerr': 0, 'RH.AlpoTranslit': 0, 'RH.HeckeTouch': 0, 'RH.TowerTouch': 0, 'RH.ErgoBand': 0, 'RH.E8Touch': 0, 'RH.RungsTouch': 0, 'RH.ErgoTemp': 0, 'RH.PhysicsOfRH': 0, 'RH.CodesLight': 0, 'RH.FrontWave': 0, 'RH.ExplicitPull': 0, 'RH.ZeroSq': 0, 'RH.SmoothedPsi': 0, 'RH.GRHWire': 0, 'RH.PsiOne': 0, 'RH.TwistedPsi': 0, 'RH.ZeroDist': 0, 'RH.IntegralConv': 0, 'RH.EulerLog': 0, 'RH.DeepEquiv': 0, 'RH.StoppedHole': 0, 'RH.GreenLadder': 0, 'RH.DigestLinks': 0, 'RH.SquashHeight': 0, 'RH.AlmostDeep': 0, 'RH.HawkingRungs': 0, 'RH.SpinReal': 0, 'RH.LatticeStates': 0, 'RH.GoldbachInput': 0, 'RH.MasulloGolden': 0, 'RH.NFIdeals': 0, 'RH.NFZeta': 0, 'RH.NFDoor': 0, 'RH.NFVonKoch': 0, 'RH.NFExplicit': 0, 'RH.NFGolden': 0, 'RH.MasulloGaps': 0, 'RH.WindowedLandau': 0, 'RH.LevelZ': 0, 'RH.ProfileZ': 0, 'RH.IwasawaNode': 0, 'RH.IcosianTower': 0, 'RH.TowerCycle': 0, 'RH.TowerDilation': 0, 'RH.ThetaLifts': 0, 'RH.WidenRicci': 0, 'RH.CyclicCode': 0, 'RH.LetterCodes': 0, 'RH.ChessboardRungs': 0, 'RH.ThermalChessboard': 0, 'RH.HodgeKernel': 0, 'RH.ClosedPolynomial': 0, 'RH.ExponentLadder': 0, 'RH.ExponentLevels': 0, 'RH.ExponentDeficit': 0, 'RH.ExponentEveryLevel': 0, 'RH.GeometricClock': 0, 'RH.DeepEveryLevel': 0, 'RH.HconvCore': 0, 'RH.HconvLevels': 0, 'RH.IwasawaHconv': 0, 'RH.TowerDoors': 0, 'RH.DRHDoors': 0, 'RH.ClockSum': 0, 'RH.KerrDoubling': 0, 'RH.PrimeDimensions': 0, 'RH.FifthsCircle': 0, 'RH.KerrFactor': 0, 'RH.ArchimedesLadder': 0, 'RH.SpiralTime': 0, 'RH.LevelPencil': 0, 'RH.ChiGen': 0, 'DesertTargetAudit': 0,
    # explicit formula and Weil positivity: the widening step in its forms, the level ladders of ζ, ℚ(i), ℚ(√−3)
    'RH.ZQSwitch': 1, 'RH.Connections': 1, 'RH.BandHM': 1, 'RH.LevelThree': 1, 'RH.LevelFour': 1, 'RH.Thesis.TheSwing': 1,
    'RH.LevinsonStep': 1, 'RH.LevinsonReflection': 1, 'RH.OddSectorTwo': 1, 'RH.CrossPairing': 1, 'RH.LevinsonEquiv': 1, 'RH.OddPrimeTwo': 1, 'RH.OddThree': 1,
    'RH.RungTwo': 1, 'RH.QiChain': 1, 'RH.QiLevelFour': 1, 'RH.QiLevelFive': 1, 'RH.WCK': 1, 'RH.QiCriterion': 1, 'RH.QiWire': 1, 'RH.Connect.SheetIdentity': 1, 'RH.EisChain': 1, 'RH.EisCriterion': 1, 'RH.ZeroModel': 1,
    # Lee-Yang
    'RH.VitaliLeeYang': 2, 'YM.EveryPhase': 2, 'RH.BrandtSites': 2, 'RH.LeeYangOpening': 2,
    # spectral: Connes-van Suijlekom's door, Connes-Consani, scattering and the Kerr rung, graph zeta
    'RH.Sections': 3, 'RH.ConnesVSQuad': 3, 'RH.DoorH3': 3, 'RH.KerrComplexTime': 3, 'RH.KerrModeMap': 3, 'RH.KerrSuperradiance': 3, 'RH.HawkingPage': 3, 'RH.HorizonWindow': 3, 'RH.BrandtSeries': 3, 'RH.LightCone': 3, 'RH.CrossThread': 3, 'RH.ModeClock': 3, 'RH.Letter': 3, 'RH.ShellLadder': 3, 'RH.TouchStep': 3, 'RH.TwelveFold': 3,
    'RH.WardSpectral': 3, 'RH.KnotsPrimes': 3, 'RH.IharaKM': 3, 'RH.WalkCounts': 4, 'RH.PhotonRow': 3, 'RH.Helicity': 3,
    'RH.EisensteinRung': 3,
    # Brandt, quaternion and Hecke: certified towers, maximal orders, Gross lattices, the photon
    'RH.CertTower': 4, 'RH.MaximalLam0': 4, 'RH.Gross23': 4, 'RH.GrossLattice': 4, 'RH.Euler23': 4,
    'RH.BrandtJoins': 4, 'RH.MonsterFlip': 4, 'RH.BornFloor': 4, 'RH.BornPhoton': 4, 'RH.PhotonPole': 4,
    'RH.YMDictionary': 4, 'RH.Thesis.Ward': 4, 'RH.ClassGaugeBridge': 4, 'RH.BoostRotation': 4, 'RH.TensorPhysics': 4, 'RH.ProofStitch': 4, 'RH.OggShtuka': 4, 'RH.ShellDoor': 4,
    'RH.E8Anisotropy': 9,
    'RH.Rank24Ladder': 9,
    'RH.GapSurvival': 4,
    'RH.PrimonAverage': 4,
    'RH.HorizonFreeEnergy': 4, 'RH.HeckeGauge': 4,
    'RH.HorizonHecke': 4, 'RH.KerrCFT': 4, 'RH.DoubleCopy': 4, 'RH.FrobeniusCouplings': 4, 'RH.HeckeAngleLaw': 4, 'RH.WilsonHecke': 4, 'RH.WilsonBessel': 4, 'RH.WilsonEdgeODE': 4, 'RH.WilsonLoops': 4, 'RH.BrandtLoops': 4, 'RH.TensorLoops': 4, 'RH.WilsonTorus': 4, 'RH.Exchange167': 4, 'RH.FabricEntropy': 4, 'RH.HeckeLeeYang': 2,
    'RH.GaussianShtuka': 9,
    'RH.GaussianLadder': 9,
    'RH.AbcEffective': 5, 'OAI.NumberTheory.ABC.Effective': 5,
    'RH.BealBridge': 5, 'OAI.NumberTheory.Beal': 5,
    'RH.TwistLadder': 9,
    'RH.FreyCollapse': 5,
    'RH.LeechLattice': 9,
    'RH.Turyn': 9,
    'RH.Jitterbug': 9,
    'RH.DeltaStep': 9,
    'RH.PrimeLadder': 9,
    'RH.ShtukaThree': 9,
    'RH.AlpogeVerified': 5,
    'RH.AbsoluteShtuka': 9,
    'RH.CdBalance': 9,
    'RH.CdData': 9,
    'RH.OctavianLift': 9,
    'RH.ERHBridge': 5,
    'RH.AbcSubspace': 5,
    'RH.AbcFormalConjectures': 5,
    'RH.CodeDescent': 9,
    'RH.MassCongruence': 5,
    'RH.LucasDiophantine': 5,
    'RH.AbcRow': 5, 'OAI.NumberTheory.ABC': 5,
    'RH.FreyStitch': 5,
    'RH.ShtukaMassLaw': 9,
    'RH.CodeLadder': 9,
    'RH.CMCorners': 5,
    'RH.HeckeHoles': 4,
    'RH.Vesica': 9,
    'RH.BrandtCells': 4,
    'RH.IcosianCorners': 9,
    'RH.LegendreLambda': 8,
    'RH.CornerSeam': 10,
    'RH.LadderSeam': 10,
    'RH.SheetSwap': 10,
    'RH.SupersingularJ': 4,
    'RH.ModularHole': 5,
    'RH.RungHoles': 10,
    'RH.GlobalHoles': 10,
    'RH.LadderHoles': 10,
    'RH.Rank24Holes': 5,
    'RH.ModularHoleZ': 5,
    'RH.Rank24Params': 5,
    'RH.Weight24': 5,
    'RH.SpinHalf': 5,
    'RH.SelbergHalf': 5,
    'RH.Glue': 5,
    'RH.CodeZeta': 5,
    'RH.GlueAll': 5,
    'RH.ZetaLadder': 5,
    'RH.AlphaDigits': 4,
    'RH.VertexWalks': 4,
    'RH.TreeTrapping': 4,
    # modular forms, CM and FLT data
    'RHIntake.EichlerRam': 5, 'RHIntake.EichlerAll': 5, 'RHIntake.FLTLink': 5, 'RHIntake.BrandtEmbed': 5,
    'RHIntake.FrSurj': 5, 'HeckeMatch': 5, 'RH.Thesis.Remainder': 5, 'RHIntake.BrandtRamanujan': 5, 'RH.FLTRamanujan': 5, 'RH.MixedEichlerShimura': 5,
    # Hodge, Gram and Krein-Langer: realisations of the Weil form
    'RH.NaturalHodgeWiring': 6, 'RH.RealisationNoGo': 6, 'RH.TowerLimit': 6, 'RH.TowerLimitRealisation': 6,
    'RH.YMPositivity': 6, 'RH.Thesis.BornHeight': 6, 'RH.GrossKeatingHeight': 6, 'RH.GhostParity': 6,
    # the Yang–Mills transfer-step forms (intake ym_krein_pencil): Krein pencil, Gram area, Wilson metric, trace doubling
    'YangMills': 6,
    # OpenAI's Yang–Mills submission: positive kernels (YM.Analysis) and their Gram completion (YM.Kernel)
    'YM': 6,
    # newer ym_gap Lean (intake plans_2026-11-17/ym_gap_newer): class families and their Ramanujan certificates, the
    # supersingular curves at 23 and 167, the golden tree, the quaternion and E8 half-steps, the Hankel criterion, its door
    'YangMills.HalfStepFamily': 4, 'YangMills.TorusTwoD': 4, 'YangMills.GoldenTree': 4, 'YangMills.Ramanujan167': 5, 'YangMills.Level23': 5,
    'YangMills.Flip167': 5, 'YangMills.Level167': 5, 'YangMills.HalfBlock': 9, 'YangMills.E8Block': 9,
    'BrandtBridge.HankelGap': 3, 'RH.YMGapNewer': 10,
    # special functions
    'RH.Thesis.Andreief': 8, 'RH.Thesis.Kerr': 8,
    # curves, lattices
    'WeilPos': 9, 'RH.FourD': 9, 'RH.HurwitzWilson': 9, 'RHIntake': 9, 'WeilConjectures': 9, 'Stacks': 9,
    # doors
    'RH.PhotonDoors': 10,
    # computation certificates
    'RH.QiCheck': 11, 'RH.QiCheck5': 11, 'RH.QiLift': 11, 'RH.QiLift5': 11, 'RH.LevelThree.KernelBlock': 11, 'RH.LevelFour.KernelBlock': 11, 'RH.AlpoClose': 1, 'RH.StepanovM5': 1, 'RH.GzDoor': 1,
    # namespaces of the whole-file modules sealed 2026-11-15 (Vendor/Whole/)
    'DesertOctavian': 0, 'DesertTransfer': 0, 'QuadraticAlgebra': 0, 'lucas': 0,
    'AttackThermal': 1, 'RH.EFBridge': 1, 'RH.HeatStep': 1, 'RH.HeatRamanujan': 1, 'RH.BoundGivesHeat': 1, 'RH.BrandtLatch': 1, 'RH.PinnedLatch': 1, 'RH.PinnedReading': 1, 'RH.SecondDiffDoor': 1, 'RH.Thesis.ArchKernel': 1, 'RH.Thesis.ArchWeld': 1, 'RH.Thesis.Assembly': 1,
    'RH.Thesis.ExplicitFormulaWindows': 1, 'RH.Thesis.GuinandWeil': 1, 'RH.Thesis.PoleTerms': 1, 'RH.Thesis.PinningLemma': 1,
    'RH.Thesis.SonnetGrind': 1,
    'RH.Thesis.PrimonGasLeeYang': 2,
    'ConnesVS': 3, 'RH.BostConnes': 3, 'RH.Intake.KNPDictionary': 3, 'RH.JacobianSpecZ': 3, 'RH.Thesis.Oscillator': 3,
    'RH.DimCascade': 6, 'RH.CollapseBridge': 6,
    'RH.FlipTemperature': 7,
    'PowerSeries': 9, 'RH.Thesis.PackingE8': 9,
    # intake thesis_final_2026-11-17: the thesis's Yang–Mills closure (Brandt), its Lee–Yang files, the bootstrap and
    # Hawking–Page identities, the level-N Eisenstein form
    'YMClosure': 4, 'Framework': 4, 'IntegerMassGapPositivity': 4, 'VacuumStability': 4,
    'YMClosure.LeeYangProof': 2, 'YMClosure.LeeYangAsano': 2, 'YMClosure.LeeYangClose': 2, 'YMClosure.LeeYangFull': 2,
    'YMClosure.LeeYangNSpin': 2, 'YMClosure.LeeYangNSpinFull': 2,
    'Framework.Substrate.SpinlessBootstrap': 1, 'Framework.Substrate.HagedornGibbsBias': 3, 'RHClose.EisensteinFricke': 5,
    'RH.WiringPass': 10, 'RH.WiringAuto': 10, 'RH.VacuousDoors': 10, 'ZetaPoleDoor': 10, 'TestA': 10, 'TestB': 10, 'TestC': 10, 'TestD': 10, 'TestE': 10, 'TestF': 10, 'TestG': 10, 'TestH': 10,
}
# Namespaces matched only exactly (their sub-namespaces are NOT swept in), so a broad parent never hides unclassified work.
AREA_OF_EXACT = {'RH': 10, 'RH.Connect': 10, 'RH.Hammer': 2, 'RH.Thesis': 1}


_FINITE_NAME = re.compile(r'_(1[1-9]|[2-9]\d|\d{3,4})$')   # a level number (11 or more) at the end of the name
_CERT = re.compile(r'(?<![A-Za-z0-9_])(?:RH\.FillM8\.)?c\d{2,4}(?![A-Za-z0-9_])')
_LEVEL_BINDER = re.compile(r'\.Prime\b|Nat\.Primes|Fact \(?\w+\.Prime|\((?:p|q|ℓ)\s*:\s*ℕ\)')   # a prime, or a level p, q, ℓ : ℕ


def scope_of(name, hyps, concl):
    """'every level' for a statement with a prime binder among its hypotheses; else 'finite' for one at named levels (a
    certificate `c<level>` or a name ending in a level number); '' otherwise (Tom 2026-11-21: "lable as well finite and every level")."""
    text = ' '.join(hyps or []) + ' ' + (concl or '')
    if _LEVEL_BINDER.search(' '.join(hyps or [])):
        return 'every level'
    if _FINITE_NAME.search(name.rsplit('.', 1)[-1]) or _CERT.search(text):
        return 'finite'
    return ''


def area_of(namespace):
    if namespace in AREA_OF_EXACT:
        return AREAS[AREA_OF_EXACT[namespace]]
    p = namespace.split('.')
    for k in range(len(p), 0, -1):
        a = AREA_OF_PREFIX.get('.'.join(p[:k]))
        if a is not None:
            return AREAS[a]
    return OTHER


def area_report(nodes):
    """Print per-area counts and the top 30 unmatched namespace prefixes (three components) for tuning the table."""
    from collections import Counter
    cnt = Counter(x['ar'] for x in nodes)
    tot = len(nodes)
    print('areas (statements per area):')
    for a in AREAS + [OTHER]:
        print(f'  {cnt.get(a, 0):5d}  {100.0 * cnt.get(a, 0) / tot:5.1f}%  {a}')
    un = Counter('.'.join(x['ns'].split('.')[:3]) for x in nodes if x['ar'] == OTHER)
    print(f'unmatched namespace prefixes (top 30 of {len(un)}):')
    for k, v in un.most_common(30):
        print(f'  {v:5d}  {k}')


def main():
    R = read_jsonl(P('dag', 'routes.jsonl'))
    gpath = P('dag', 'graph.jsonl')
    if not os.path.exists(gpath):
        sys.exit('dag/graph.jsonl missing: run `lake env lean scripts/graph.lean` first')
    G = {g['name']: g for g in read_jsonl(gpath)}
    Y = {}
    try:
        for e in parse_nodes_yaml(P('dag', 'nodes.yaml')):
            if e.get('name'):
                Y[e['name']] = e
    except OSError:
        pass

    by = {r['name']: r for r in R}
    # intake theorems (dag/intake_graph.jsonl, written by scripts/intake_graph.py): proved in Lean from intake/, not frozen
    ipath = P('dag', 'intake_graph.jsonl')
    IG = sorted((x for x in read_jsonl(ipath) if x['name'] not in by), key=lambda x: x['name']) if os.path.exists(ipath) else []
    names = sorted(by) + [x['name'] for x in IG]
    idx = {n: i for i, n in enumerate(names)}
    ix = lambda xs: sorted(idx[x] for x in xs if x in idx)
    nodes = []
    missing_graph = 0
    for n in names[:len(by)]:
        r = by[n]
        g = G.get(n)
        if g is None:
            missing_graph += 1
            g = {'namespace': n.rsplit('.', 1)[0] if '.' in n else '', 'deps': [], 'twins': [], 'defs': []}
        mod = r['module']
        tf = mod.replace('.', '/') + '.lean'
        sid = mod.split('.', 1)[1][len('Thm_'):] if mod.startswith('Theorems.Thm_') else ''
        sf = f'Solutions/S_{sid}.lean' if sid and os.path.exists(P('Solutions', f'S_{sid}.lean')) else ''
        y = Y.get(n, {})
        en, route = prose_of(y.get('statement', ''))
        nodes.append({
            'n': n, 'ns': g['namespace'], 'm': mod, 'f': tf, 's': sf,
            'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'],
            'h': r['hyps'], 'c': r['concl'],
            'ro': ix(r['reaches_open']), 'ub': ix(r['used_by_doors']),
            'dp': ix(g['deps']), 'tw': ix(g['twins']), 'df': g['defs'],
            'ar': area_of(g['namespace']), 'en': en, 'rt': route, 'ti': y.get('tier', ''), 'bp': y.get('blueprint', ''), 'src': y.get('source', ''),
            'sc': scope_of(n, r['hyps'], r['concl']),
        })
    # an intake theorem is used by the intake doors that reach it through intake edges
    IB = {x['name']: x for x in IG}
    ub_of = {}
    for d in (x for x in IG if x['door'] or x['equiv']):
        seen, st = set(), list(d['intake_deps'])
        while st:
            v = st.pop()
            if v in seen or v not in IB:
                continue
            seen.add(v)
            st += IB[v]['intake_deps']
        for v in seen:
            ub_of.setdefault(v, []).append(d['name'])
    for x in IG:
        nodes.append({
            'n': x['name'], 'ns': x['namespace'], 'm': x['module'], 'f': x['source'], 's': '',
            'o': x['open'], 'd': x['door'], 'e': x['equiv'], 'l': False, 'h': x['hyps'], 'c': x['concl'],
            'ro': ix(x['reaches_open']), 'ub': ix(ub_of.get(x['name'], [])),
            'dp': ix(x['deps'] + x['intake_deps']), 'tw': ix(x['twins']), 'df': [],
            'ar': area_of(x['namespace']), 'en': '', 'rt': '', 'ti': 'intake', 'bp': '', 'src': '',
            'it': 1, 'ax': x['axioms'], 'sc': scope_of(x['name'], x['hyps'], x['concl']),
        })
    area_report(nodes)
    sealed_nodes = nodes[:len(by)]
    data = {'areas': AREAS + [OTHER], 'nodes': nodes, 'root': 'RH.riemann_hypothesis',
            'counts': {'statements': len(by), 'intake': len(IG), 'edges': sum(len(x['dp']) for x in nodes),
                       'doors': sum(1 for x in sealed_nodes if x['d']), 'open': sum(1 for x in sealed_nodes if x['o']),
                       'intake_doors': sum(1 for x in IG if x['door'])}}
    for x in nodes:   # the page carries the area as an index into data.areas
        x['ar'] = data['areas'].index(x['ar'])
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    html = TEMPLATE.replace('/*__DATA__*/', blob)
    os.makedirs(P('dag', 'viewer'), exist_ok=True)
    out = P('dag', 'viewer', 'index.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(html)
    print(f'viewer: {len(by)} statements + {len(IG)} intake theorems ({data["counts"]["intake_doors"]} intake doors), '
          f'{data["counts"]["edges"]} direct edges, {data["counts"]["doors"]} doors, '
          f'{data["counts"]["open"]} open; {len(Y)} registry entries; '
          f'{missing_graph} statements missing from graph.jsonl (rerun scripts/graph.lean if > 0); '
          f'wrote dag/viewer/index.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>RH proof DAG</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3; --loose:#8a8f98;
  --intake:#0f766e; --intake-bg:#e6f6f4;
  --edge:#b9bbc0; --edge-hi:#2a5bd7; --shadow:0 1px 2px rgba(0,0,0,.06);
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root{
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f; --loose:#80868f;
    --intake:#5eead4; --intake-bg:#12302c;
    --edge:#4a4f57; --edge-hi:#7aa2ff; --shadow:none;
  }
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
nav{display:flex;gap:2px}
#nav{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px;z-index:6}
@media (max-width:700px){header h1{display:none}}
nav a.on{background:var(--soft);font-weight:600}
nav a:hover{text-decoration:none;background:var(--soft)}
.hist{display:flex;gap:4px}
.hist button,.btn{font:inherit;font-size:13px;padding:4px 10px;border:1px solid var(--line);background:var(--panel);
  color:var(--ink);border-radius:6px;cursor:pointer}
.hist button:hover,.btn:hover{background:var(--soft)}
.btn.on{background:var(--soft);font-weight:600}
#q{font:inherit;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;background:var(--bg);
  color:var(--ink);flex:0 1 190px;min-width:100px}
.spacer{flex:1}
#wrap{display:grid;grid-template-columns:minmax(0,1fr) 440px;gap:0;min-height:calc(100vh - var(--hdr,40px))}
#main{padding:18px 20px 60px;min-width:0}
#side{border-left:1px solid var(--line);background:var(--panel);padding:16px 18px 60px;position:sticky;top:var(--hdr,40px);
  height:calc(100vh - var(--hdr,40px));overflow:auto}
@media (max-width:1000px){#wrap{grid-template-columns:1fr}#side{position:static;height:auto;border-left:0;border-top:1px solid var(--line)}}
h2{font-size:20px;margin:4px 0 6px;font-weight:650}
h3{font-size:15px;margin:22px 0 8px;font-weight:650}
.sub{color:var(--muted);font-size:14px;margin:0 0 14px}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
pre{white-space:pre-wrap;word-break:break-word;margin:0;line-height:1.45}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin-right:4px;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-scope{color:var(--muted,inherit);border-color:currentColor;border-style:dotted}
.b-loose{color:var(--loose);border-color:var(--loose)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-intake{color:var(--intake);background:var(--intake-bg);border-color:var(--intake);border-style:dashed}
.card{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px;margin:0 0 10px;box-shadow:var(--shadow)}
.card .title{font-family:var(--mono);font-size:13.5px;font-weight:600;word-break:break-all}
.card .meta{color:var(--muted);font-size:13px;margin:2px 0 6px}
.hyp{border-left:3px solid var(--line);padding:2px 0 2px 10px;margin:4px 0}
.goal{border-left:3px solid var(--door);padding:2px 0 2px 10px;margin:6px 0 0}
.inputs{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:8px}
.input{border:1.5px dashed var(--open);background:var(--open-bg);border-radius:8px;padding:8px 10px}
.input.inst{border-color:var(--line);background:var(--soft)}
.input .k{font-size:11.5px;color:var(--muted);font-family:var(--sans);margin-bottom:3px}
.chip{display:inline-block;font-family:var(--mono);font-size:12px;padding:2px 8px;margin:2px 4px 2px 0;border-radius:6px;
  background:var(--soft);border:1px solid var(--line);color:var(--ink);cursor:pointer;word-break:break-all;text-align:left}
.chip:hover{border-color:var(--accent);text-decoration:none}
.chip.open{border-color:var(--open);color:var(--open)}
.chip.door{border-color:var(--door)}
.chip.intake{border-style:dashed;border-color:var(--intake)}
.chip.sel{outline:2px solid var(--accent)}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:12px}
@media (max-width:700px){.grid2{grid-template-columns:1fr}}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{font-size:12.5px;color:var(--muted);font-weight:600}
td.num,th.num{text-align:right;font-variant-numeric:tabular-nums}
tr.ns-top{cursor:pointer} tr.ns-top:hover td{background:var(--soft)}
details{margin:4px 0} summary{cursor:pointer;color:var(--ink)} summary::marker{color:var(--muted)}
.tree ul{list-style:none;margin:0;padding-left:18px;border-left:1px solid var(--line)}
.tree>ul{padding-left:0;border-left:0}
.tree li{margin:2px 0}
.tree .chip{word-break:normal;overflow-wrap:anywhere}
.tree .tog{display:inline-block;width:16px;color:var(--muted);cursor:pointer;user-select:none;font-family:var(--mono)}
.tree .seen{color:var(--muted);font-size:12px}
.gbox{background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:auto;max-height:72vh;position:relative}
.gbox svg{display:block}
.gtools{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin:0 0 8px;font-size:13px;color:var(--muted)}
svg .nd rect{fill:var(--panel);stroke:var(--line);stroke-width:1.2}
svg .nd.sealed rect{fill:var(--sealed-bg);stroke:var(--sealed)}
svg .nd.open rect{fill:var(--open-bg);stroke:var(--open);stroke-width:2}
svg .nd.intake rect{fill:var(--intake-bg);stroke:var(--intake);stroke-dasharray:5 3}
svg .nd.door rect{stroke:var(--door);stroke-width:2}
svg .nd.equiv rect{fill:var(--equiv-bg);stroke:var(--equiv)}
svg .nd.live rect{stroke-dasharray:0}
svg .nd.focus rect{stroke:var(--accent);stroke-width:3}
svg .nd.sel rect{stroke:var(--accent);stroke-width:3}
svg .nd text{fill:var(--ink);font-family:var(--mono);font-size:11.5px}
svg .nd text.ns{fill:var(--muted);font-size:10px}
svg .nd{cursor:pointer}
svg .nd .livebar{fill:var(--live)}
svg path.e{fill:none;stroke:var(--edge);stroke-width:1.2}
svg path.e.hi{stroke:var(--edge-hi);stroke-width:2}
svg path.e.tw{stroke-dasharray:4 3}
svg .more text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.legend{display:flex;flex-wrap:wrap;gap:8px 16px;font-size:13px;color:var(--muted);align-items:center}
.sw{display:inline-block;width:22px;height:13px;border-radius:3px;vertical-align:-2px;margin-right:5px;border:1.5px solid var(--line);background:var(--panel)}
.sw.open{background:var(--open-bg);border-color:var(--open)} .sw.sealed{background:var(--sealed-bg);border-color:var(--sealed)}
.sw.door{border-color:var(--door);border-width:2px} .sw.equiv{background:var(--equiv-bg);border-color:var(--equiv)}
.sw.live{border-left:5px solid var(--live)}
.sw.intake{background:var(--intake-bg);border-color:var(--intake);border-style:dashed}
#side h2{font-size:15px;font-family:var(--mono);word-break:break-all;margin-top:0}
#side .sec{margin:14px 0 4px;font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
#side .empty{color:var(--muted);font-size:13.5px}
.prose{font-size:14px;line-height:1.55}
.note{font-size:12.5px;color:var(--muted)}
.list{columns:2 280px;column-gap:16px}
.list>div{break-inside:avoid}
.kpi{display:flex;gap:10px;flex-wrap:wrap;margin:6px 0 16px}
.kpi div{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:6px 12px;font-size:13px;color:var(--muted)}
.kpi b{display:block;font-size:18px;color:var(--ink);font-variant-numeric:tabular-nums}
.chip.ar{border-left:4px solid var(--ac,var(--line))}
.dim{opacity:.22}
svg .nd.dim{opacity:.18}
svg .nd .arbar{stroke:none}
#af{font:inherit;font-size:13px;padding:3px 6px;flex:0 1 auto;min-width:0;max-width:150px !important;border:1px solid var(--line);border-radius:6px;background:var(--bg);color:var(--ink);max-width:260px}
.aleg{display:flex;flex-wrap:wrap;gap:6px 8px;margin:0 0 12px}
.aleg a{display:inline-flex;gap:6px;align-items:center;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:999px;color:var(--ink);background:var(--panel)}
.aleg a.on{border-color:var(--accent);font-weight:600;background:var(--soft)}
.aleg a:hover{text-decoration:none;background:var(--soft)}
.dot{display:inline-block;width:10px;height:10px;border-radius:50%;background:var(--ac,var(--loose))}
.abadge{display:inline-flex;gap:5px;align-items:center;font-size:12px;color:var(--muted);margin-right:6px}
.livebanner{border:1.5px solid var(--live);background:var(--live-bg);border-radius:10px;padding:10px 14px;margin:8px 0 12px}
.abar{display:flex;height:12px;border-radius:6px;overflow:hidden;border:1px solid var(--line);margin:4px 0 8px}
.abar span{display:block;height:100%}
</style>
</head>
<body>
<header>
  <h1>RH proof DAG</h1>
  <nav id="nav">
    <a href="#/live" data-v="live">0 · Live path</a>
    <a href="#/routes" data-v="routes">1 · Routes</a>
    <a href="#route=" data-v="route">Route pages</a>
    <a href="#/areas" data-v="areas">Areas</a>
    <a href="#/ns" data-v="ns">Namespaces</a>
    <a href="#/loose" data-v="loose">Loose</a>
    <a href="#/legend" data-v="legend">Legend</a>
  </nav>
  <div class="hist"><button onclick="history.back()" title="Back">&larr;</button><button onclick="history.forward()" title="Forward">&rarr;</button></div>
  <details><summary>Pages ▾</summary><nav id="pages"><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="dec13.html">New in Lean: 13 December</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a></nav></details>
  <select id="af" title="Filter by area of mathematics"></select>
  <input id="q" type="search" placeholder="Search names (substring)…" autocomplete="off">
</header>
<div id="wrap"><main id="main"></main><aside id="side"></aside></div>
<script id="data" type="application/json">/*__DATA__*/</script>
<script>
'use strict';
const D = JSON.parse(document.getElementById('data').textContent);
const N = D.nodes, BY = new Map(N.map((x, i) => [x.n, i]));
const RD = N.map(() => []);                       // direct dependents
N.forEach((x, i) => x.dp.forEach(j => RD[j].push(i)));
const USES = N.map(() => []);                     // door -> everything it reaches (from used_by_doors)
N.forEach((x, i) => x.ub.forEach(d => USES[d].push(i)));
const ROOT = BY.get(D.root);
const AREAS = D.areas;
const acol = k => k === AREAS.length - 1 ? 'hsl(0 0% 55%)' : `hsl(${Math.round(k * 360 / (AREAS.length - 1))} 62% 48%)`;
let AF = -1;                                       // area filter: index into AREAS, -1 = all
try { const v = sessionStorage.getItem('area'); if (v !== null && +v >= -1 && +v < AREAS.length) AF = +v; } catch (e) {}
const inArea = i => AF < 0 || N[i].ar === AF;
const AIDX = AREAS.map(() => []);
N.forEach((x, i) => AIDX[x.ar].push(i));
const areaDot = k => `<span class="dot" style="--ac:${acol(k)}"></span>`;
const areaTag = i => `<span class="abadge">${areaDot(N[i].ar)}${esc(AREAS[N[i].ar])}</span>`;
const isHelper = x => !x.d && !x.e;
const isLoose = x => isHelper(x) && x.ub.length === 0;
// open statements reachable along direct edges (cached)
const OR = new Array(N.length);
function openReach(i){
  if (OR[i]) return OR[i];
  const seen = new Set([i]), st = [i], res = [];
  while (st.length){ const v = st.pop(); if (N[v].o) res.push(v); for (const w of N[v].dp) if (!seen.has(w)){ seen.add(w); st.push(w); } }
  return OR[i] = res;
}
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => { const p = n.split('.'); return p[p.length-1]; };
const tail = (s, k) => s.length > k ? '…' + s.slice(s.length - k + 1) : s;
const cut = (s, k) => s.length > k ? s.slice(0, k - 1) + '…' : s;
const enc = encodeURIComponent;
const prose = t => esc(tex(t)).replace(/`([^`]+)`/g, '<code>$1</code>');
function tex(s){ // light-touch LaTeX-to-text; registry prose only
  const M = {'\\zeta':'ζ','\\Gamma':'Γ','\\xi':'ξ','\\pi':'π','\\rho':'ρ','\\sigma':'σ','\\lambda':'λ','\\mu':'μ','\\chi':'χ',
    '\\Lambda':'Λ','\\varepsilon':'ε','\\epsilon':'ε','\\alpha':'α','\\beta':'β','\\gamma':'γ','\\delta':'δ','\\theta':'θ',
    '\\kappa':'κ','\\phi':'φ','\\varphi':'φ','\\psi':'ψ','\\omega':'ω','\\Phi':'Φ','\\Psi':'Ψ','\\neq':'≠','\\ne':'≠','\\le':'≤','\\leq':'≤',
    '\\ge':'≥','\\geq':'≥','\\to':'→','\\infty':'∞','\\in':'∈','\\notin':'∉','\\mathbb N':'ℕ','\\mathbb Z':'ℤ','\\mathbb Q':'ℚ',
    '\\mathbb R':'ℝ','\\mathbb C':'ℂ','\\cdot':'·','\\times':'×','\\sum':'Σ','\\prod':'Π','\\int':'∫','\\sqrt':'√','\\pm':'±',
    '\\subseteq':'⊆','\\subset':'⊂','\\cap':'∩','\\cup':'∪','\\forall':'∀','\\exists':'∃','\\iff':'⇔','\\Rightarrow':'⇒',
    '\\implies':'⇒','\\langle':'⟨','\\rangle':'⟩','\\|':'‖','\\ldots':'…','\\dots':'…','\\circ':'∘','\\mapsto':'↦','\\approx':'≈'};
  s = s.replace(/\\operatorname\{([^}]*)\}/g, '$1').replace(/\\mathrm\{([^}]*)\}/g, '$1').replace(/\\text\{([^}]*)\}/g, '$1')
       .replace(/\\(?:left|right|big|Big|,|;|!|quad)/g, ' ').replace(/\\frac\{([^}]*)\}\{([^}]*)\}/g, '($1)/($2)')
       .replace(/\\mathbb\{([NZQRC])\}/g, '\\mathbb $1');
  s = s.replace(/\\[A-Za-z]+(?: [NZQRC](?![A-Za-z]))?|\\\|/g, m => M[m] !== undefined ? M[m] : m);
  return s.replace(/\$/g, '').replace(/[{}]/g, '').replace(/ {2,}/g, ' ');
}

// ---------- routing ----------
let SEL = null;
function parseHash(){
  const raw = location.hash;
  if (raw.startsWith('#route=')){                  // #route=<door name>  (empty = the route index)
    const [rp, rq] = raw.slice(7).split('&sel=');
    return {view: 'route', arg: decodeURIComponent(rp), sel: rq ? decodeURIComponent(rq) : null};
  }
  const h = raw.replace(/^#\/?/, '');
  const [path, qs] = h.split('&sel=');
  const k = path.indexOf('/');
  const view = (k < 0 ? path : path.slice(0, k)) || 'live';
  const arg = k < 0 ? '' : decodeURIComponent(path.slice(k + 1));
  return {view, arg, sel: qs ? decodeURIComponent(qs) : null};
}
function viewHash(view, arg){ if (view === 'route') return '#route=' + enc(arg || ''); return '#/' + view + (arg ? '/' + enc(arg) : ''); }
function go(view, arg){ location.hash = viewHash(view, arg); }
function select(i){ // select keeps the current view, adds &sel= to the hash (so back/forward work)
  const {view, arg} = parseHash();
  location.hash = viewHash(view, arg) + '&sel=' + enc(N[i].n);
}
function openNode(i){ go(N[i].d || N[i].e ? 'door' : 'node', N[i].n); }
window.addEventListener('hashchange', render);
document.addEventListener('click', ev => {
  const a = ev.target.closest('[data-i]');
  if (!a) return;
  ev.preventDefault();
  const i = +a.dataset.i;
  if (a.dataset.go || ev.metaKey || ev.ctrlKey) return openNode(i);
  clearTimeout(clickT); clickT = setTimeout(() => select(i), ev.detail > 1 ? 1e9 : 220);
});
let clickT = null;
document.addEventListener('dblclick', ev => { const a = ev.target.closest('[data-i]'); if (a){ ev.preventDefault(); clearTimeout(clickT); openNode(+a.dataset.i); } });
const qEl = document.getElementById('q');
let qT = null;
qEl.addEventListener('input', () => { clearTimeout(qT); qT = setTimeout(() => { if (qEl.value.trim()) go('search', qEl.value.trim()); }, 250); });
qEl.addEventListener('keydown', e => { if (e.key === 'Enter' && qEl.value.trim()) go('search', qEl.value.trim()); });

function chip(i, opts){
  const x = N[i]; const cls = ['chip']; if (x.o) cls.push('open'); if (x.it) cls.push('intake'); if (x.d || x.e) cls.push('door'); if (SEL === i) cls.push('sel');
  const label = opts && opts.full ? x.n : (opts && opts.label) || x.n;
  cls.push('ar'); if (!inArea(i)) cls.push('dim');
  return `<a href="${viewHash(x.d||x.e?'door':'node', x.n)}" class="${cls.join(' ')}" style="--ac:${acol(x.ar)}" data-i="${i}" title="${esc(x.n)} — ${esc(AREAS[x.ar])}">${esc(label)}</a>`;
}
function badges(x){
  let b = '';
  b += x.o ? '<span class="badge b-open">open</span>' : x.it ? '<span class="badge b-intake">intake</span>' : '<span class="badge b-sealed">sealed</span>';
  if (x.d) b += '<span class="badge b-door">door</span>';
  if (x.e) b += '<span class="badge b-equiv">≡ RH</span>';
  if (x.l) b += '<span class="badge b-live">live</span>';
  if (x.sc) b += `<span class="badge b-scope">${x.sc}</span>`;
  if (!x.o && (x.d || x.e) && x.ro.filter(j => j !== BY.get(x.n)).length) b += '<span class="badge b-rests">rests on open</span>';
  if (isLoose(x)) b += '<span class="badge b-loose">loose</span>';
  return b;
}
function stmtPre(x, maxHyp){
  let hs = x.h;
  let more = '';
  if (maxHyp && hs.length > maxHyp){ more = `<div class="note">… ${hs.length - maxHyp} more hypotheses</div>`; hs = hs.slice(0, maxHyp); }
  return (hs.length ? hs.map(h => `<div class="hyp"><pre>${esc(h)}</pre></div>`).join('') : '<div class="note">(no explicit hypotheses)</div>') + more +
    `<div class="goal"><pre>⊢ ${esc(x.c)}</pre></div>`;
}

// ---------- side panel ----------
function renderSide(){
  const S = document.getElementById('side');
  if (SEL === null){
    S.innerHTML = `<div class="sec">Details</div><p class="empty">Click any statement to see it here. Double-click (or ⌘/Ctrl-click) opens its own view.</p>
      <div class="sec">This build</div><p class="note">${D.counts.statements} frozen statements and ${D.counts.intake} intake theorems
      (${D.counts.intake_doors} intake doors), ${D.counts.edges} direct edges,
      ${D.counts.doors} doors, ${D.counts.open} open. Status is read from Lean (<code>dag/routes.jsonl</code>, <code>dag/graph.jsonl</code>,
      <code>dag/intake_graph.jsonl</code>);
      the plain-English lines come from <code>dag/nodes.yaml</code> and carry no status.</p>` + legendHTML();
    return;
  }
  const i = SEL, x = N[i];
  const deps = x.dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const tw = new Set(x.tw);
  const rd = RD[i].slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const orc = openReach(i).filter(j => j !== i);
  let h = `<h2>${esc(x.n)}</h2><div>${badges(x)}</div>
    <div style="margin-top:8px;display:flex;gap:6px;flex-wrap:wrap">
      <a class="btn" href="${viewHash('node', x.n)}">Neighbourhood graph</a>
      ${x.d || x.e ? `<a class="btn" href="${viewHash('door', x.n)}">Route view</a>` : ''}
    </div>
    <div class="sec">Area</div><div><a class="abadge" href="#/areas/${enc(AREAS[x.ar])}">${areaDot(x.ar)}${esc(AREAS[x.ar])}</a></div>
    ${x.d || x.e ? `<div style="margin-top:6px"><a class="btn" href="${viewHash('route', x.n)}">Route page</a></div>` : ''}
    <div class="sec">Lean statement</div>${stmtPre(x)}`;
  if (x.en || x.rt){
    h += `<div class="sec">Plain English <span style="text-transform:none;font-weight:400">(nodes.yaml)</span></div>`;
    if (x.en) h += `<div class="prose">${prose(x.en)}</div>`;
    if (x.rt) h += `<div class="note" style="margin-top:4px">Route note: ${prose(x.rt)}</div>`;
  }
  h += `<div class="sec">Status (from Lean)</div><div class="prose">${x.o ? 'Open: its proof uses <code>sorry</code>.' : x.it ? `Intake: proved in Lean from <code>${esc(x.f)}</code>, compiled as a module, not frozen. Axioms: <code>${esc(x.ax.join(', '))}</code>.` : 'Sealed: its proof is closed.'}
    ${x.l ? ' On the live path from <code>RH.riemann_hypothesis</code>.' : ''}
    ${orc.length ? `<br>Its proof reaches ${orc.length} open statement${orc.length>1?'s':''}: ` + orc.map(j => chip(j)).join('') : ''}</div>`;
  h += `<div class="sec">Used by routes (${x.ub.length})</div>` + (x.ub.length ? x.ub.map(j => chip(j)).join('') : `<div class="empty">${x.d||x.e ? '—' : 'No route uses it (loose).'}</div>`);
  h += `<div class="sec">Direct dependencies (${deps.length})</div>` + (deps.length ? deps.map(j => chip(j) + (tw.has(j) ? '<span class="note"> via vendored copy</span>' : '')).join(' ') : '<div class="empty">None: uses no other frozen statement.</div>');
  h += `<div class="sec">Direct dependents (${rd.length})</div>` + (rd.length ? rd.map(j => chip(j)).join('') : '<div class="empty">No frozen statement uses it directly.</div>');
  if (x.df.length) h += `<div class="sec">Definitions in its type</div><div>${x.df.map(d => `<code class="chip" style="cursor:default">${esc(d)}</code>`).join('')}</div>`;
  h += `<div class="sec">Files</div><div class="mono"><a href="../../${esc(x.f)}">${esc(x.f)}</a>${x.s ? `<br><a href="../../${esc(x.s)}">${esc(x.s)}</a>` : ''}</div>`;
  h += `<div class="note" style="margin-top:4px">namespace <code>${esc(x.ns)}</code>${x.ti ? ` · tier ${esc(x.ti)}` : ''}${x.bp ? ` · <code>${esc(x.bp)}</code>` : ''}</div>`;
  if (x.src) h += `<details><summary class="note">Source (registry)</summary><div class="note mono" style="word-break:break-word">${esc(x.src)}</div></details>`;
  S.innerHTML = h;
  S.scrollTop = 0;
}

// ---------- graph drawing (layered, on demand) ----------
const BW = 236, BH = 42, GX = 18, GY = 64, PAD = 16;
function drawGraph(el, ids, opts){
  opts = opts || {};
  const set = new Set(ids);
  const E = [];
  for (const u of ids) for (const v of N[u].dp) if (set.has(v)) E.push([u, v]);
  const inn = new Map(ids.map(i => [i, []])), out = new Map(ids.map(i => [i, []]));
  for (const [u, v] of E){ out.get(u).push(v); inn.get(v).push(u); }
  // layers: fixed if given, else longest path from the top
  const L = new Map();
  if (opts.layer) ids.forEach(i => L.set(i, opts.layer.get(i)));
  else {
    const indeg = new Map(ids.map(i => [i, inn.get(i).length])); const q = ids.filter(i => indeg.get(i) === 0);
    ids.forEach(i => L.set(i, 0));
    const order = []; while (q.length){ const u = q.shift(); order.push(u); for (const v of out.get(u)){ L.set(v, Math.max(L.get(v), L.get(u) + 1)); indeg.set(v, indeg.get(v) - 1); if (indeg.get(v) === 0) q.push(v); } }
  }
  const nl = Math.max(0, ...ids.map(i => L.get(i))) + 1;
  let layers = Array.from({length: nl}, () => []);
  ids.forEach(i => layers[L.get(i)].push(i));
  layers.forEach(l => l.sort((a, b) => (N[a].n < N[b].n ? -1 : 1)));
  const pos = new Map();
  const setPos = () => layers.forEach(l => l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1))));
  setPos();
  for (let it = 0; it < 6; it++){
    const down = it % 2 === 0;
    const seq = down ? layers.slice(1) : layers.slice(0, -1).reverse();
    for (const l of seq){
      const bc = new Map(l.map(v => { const nb = down ? inn.get(v) : out.get(v); return [v, nb.length ? nb.reduce((s, w) => s + pos.get(w), 0) / nb.length : pos.get(v)]; }));
      l.sort((a, b) => bc.get(a) - bc.get(b)); l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1)));
    }
  }
  // wrap wide layers into rows
  const avail = Math.max(480, (el.clientWidth || 900) - 2 * PAD);
  const perRow = Math.max(4, Math.floor((avail + GX) / (BW + GX)));
  const rows = [];
  layers.forEach(l => { for (let k = 0; k < l.length; k += perRow) rows.push(l.slice(k, k + perRow)); if (!l.length) {} });
  const xy = new Map();
  const W = Math.max(...rows.map(r => r.length), 1) * (BW + GX) - GX + 2 * PAD;
  rows.forEach((r, ri) => { const rw = r.length * (BW + GX) - GX; const x0 = PAD + (W - 2 * PAD - rw) / 2; r.forEach((v, k) => xy.set(v, [x0 + k * (BW + GX), PAD + ri * (BH + GY)])); });
  const H = rows.length * (BH + GY) - GY + 2 * PAD + (opts.more ? 24 : 0);
  let s = `<svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" xmlns="http://www.w3.org/2000/svg">`;
  for (const [u, v] of E){
    const [x1, y1] = xy.get(u), [x2, y2] = xy.get(v);
    const ax = x1 + BW / 2, ay = y1 + BH, bx = x2 + BW / 2, by = y2;
    let d;
    if (by > ay) { const m = (by - ay) / 2; d = `M${ax},${ay} C${ax},${ay + m} ${bx},${by - m} ${bx},${by}`; }
    else { d = `M${ax},${ay} C${ax},${ay + 40} ${bx},${by - 40} ${bx},${by}`; }
    const tw = N[u].tw.includes(v) ? ' tw' : '';
    s += `<path class="e${tw}" data-u="${u}" data-v="${v}" d="${d}"/>`;
  }
  for (const v of ids){
    const x = N[v], [px, py] = xy.get(v);
    const cls = ['nd', x.o ? 'open' : x.it ? 'intake' : 'sealed']; if (x.d) cls.push('door'); if (x.e && !x.d) cls.push('equiv'); if (opts.focus === v) cls.push('focus'); if (SEL === v) cls.push('sel'); if (!inArea(v)) cls.push('dim');
    const ns = x.ns.replace(/^RH\./, '');
    s += `<g class="${cls.join(' ')}" data-i="${v}" transform="translate(${px},${py})"><title>${esc(x.n)}${x.o ? ' (open)' : ''} — ${esc(AREAS[x.ar])}</title>
      <rect width="${BW}" height="${BH}" rx="7"/>${x.l ? `<rect class="livebar" x="0" y="0" width="5" height="${BH}" rx="2" style="stroke:none"/>` : ''}<rect class="arbar" x="${BW - 6}" y="0" width="6" height="${BH}" rx="2" fill="${acol(x.ar)}"/>
      <text x="10" y="17">${esc(cut(short(x.n), 31))}</text><text class="ns" x="10" y="32">${esc(tail(ns, 36))}</text></g>`;
  }
  if (opts.more) s += `<g class="more"><text x="${PAD}" y="${H - 8}">${esc(opts.more)}</text></g>`;
  s += '</svg>';
  el.innerHTML = s;
  const svg = el.querySelector('svg');
  svg.addEventListener('mouseover', ev => { const g = ev.target.closest('.nd'); if (!g) return; const i = g.dataset.i; svg.querySelectorAll('path.e').forEach(p => p.classList.toggle('hi', p.dataset.u === i || p.dataset.v === i)); });
  svg.addEventListener('mouseleave', () => svg.querySelectorAll('path.e.hi').forEach(p => p.classList.remove('hi')));
}

// ---------- views ----------
const M = () => document.getElementById('main');
function legendHTML(){
  return `<div class="sec">Legend</div><div class="legend">
    <span><span class="sw open"></span>open (<code>sorry</code>)</span><span><span class="sw sealed"></span>sealed</span>
    <span><span class="sw intake"></span>intake (proved in Lean from <code>intake/</code>, not frozen)</span>
    <span><span class="sw door"></span>door (concludes RH / leaf / ζ ≠ 0)</span><span><span class="sw equiv"></span>≡ RH (an Iff)</span>
    <span><span class="sw live"></span>live (root reaches it)</span><span><span class="badge b-loose">loose</span> no route uses it</span>
    <span>— edge: “uses”, top uses bottom; dashed = via a vendored copy</span></div>`;
}
function vLegend(){
  M().innerHTML = `<h2>Legend and how to read this</h2>
  <p class="sub">Every box is a frozen statement (one <code>Theorems/Thm_*.lean</code>) or, dashed and marked intake, a theorem of an
  intake file compiled as a module (<code>scripts/intake_graph.py</code>). An edge A → B means A's statement or proof
  uses B, following through solutions, vendored theorems and definitions to the next frozen statement.</p>${legendHTML()}
  <h3>Levels</h3><div class="prose"><p><b>0 · Live path</b>: the root <code>RH.riemann_hypothesis</code> and the chain down to the open inputs it still needs.</p>
  <p><b>1 · Routes</b>: every door (a statement concluding RH, the thesis RH, the leaf, or ζ s ≠ 0), grouped live / rests on open / sealed reduction, with its hypotheses; equivalences with RH listed apart.</p>
  <p><b>2 · A route</b>: click a door: its hypotheses are the missing inputs; below them the statements its proof uses, as a tree and a graph.</p>
  <p><b>Any statement</b>: click to see it in the side panel; double-click or “Neighbourhood graph” for its own view. Back/forward work.</p></div>
  <h3>Where the data comes from</h3><p class="note">Regenerate with <code>lake env lean scripts/routes.lean</code>, <code>lake env lean scripts/graph.lean</code>, then
  <code>/usr/bin/python3 scripts/viewer.py</code>. Open / sealed / live / door are read off the kernel environment; nothing here is typed by hand.</p>`;
}

function liveSpine(){
  // live statements on a path from the root to an open live statement
  const live = N.map((x, i) => i).filter(i => N[i].l);
  const liveSet = new Set(live);
  const toOpen = new Set();
  const memo = new Map();
  const reachesOpen = v => { if (memo.has(v)) return memo.get(v); memo.set(v, false); let r = N[v].o; for (const w of N[v].dp) if (liveSet.has(w) && reachesOpen(w)) r = true; memo.set(v, r); return r; };
  live.forEach(v => { if (reachesOpen(v)) toOpen.add(v); });
  // plus the doors / equivalences those statements apply directly (the reductions that consume the open inputs)
  const spine = new Set(toOpen);
  toOpen.forEach(v => N[v].dp.forEach(w => { if (N[w].d || N[w].e) spine.add(w); }));
  return {live, spine: [...spine]};
}
function vLive(){
  const {live, spine} = liveSpine();
  const openLive = live.filter(i => N[i].o);
  const showAll = parseHash().arg === 'all';
  const ids = showAll ? live : (spine.length ? spine : [ROOT]);
  const liveDoors = live.filter(i => N[i].d || N[i].e).sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  M().innerHTML = `<h2>Level 0 · The live proof path</h2>
    <p class="sub">What <code>RH.riemann_hypothesis</code> rests on today. ${openLive.length ? `The root reaches ${openLive.length} open statement${openLive.length>1?'s':''}; every <code>sorryAx</code> in FinalCheck comes from ${openLive.length>1?'them':'it'}.` : 'The root reaches no open statement.'}</p>
    <div class="kpi"><div><b>${live.length}</b>live statements</div><div><b>${openLive.length}</b>open on the live path</div><div><b>${liveDoors.length}</b>live doors</div><div><b>${D.counts.statements}</b>frozen statements</div></div>
    <h3>Open inputs</h3>${openLive.map(i => `<div class="card"><div class="title">${chip(i, {full: true})}</div><div class="meta">${badges(N[i])}</div>${stmtPre(N[i])}</div>`).join('') || '<p class="note">None: the root is closed.</p>'}
    <h3>The chain</h3>
    <div class="gtools"><a class="btn ${showAll ? '' : 'on'}" href="#/live">Root → open inputs (${spine.length})</a><a class="btn ${showAll ? 'on' : ''}" href="#/live/all">All live statements (${live.length})</a><span>Click a box for details; double-click to open it.</span></div>
    <div class="gbox" id="g"></div>
    <h3>Doors on the live path</h3><div>${liveDoors.map(i => chip(i)).join('')}</div>`;
  drawGraph(document.getElementById('g'), ids, {focus: ROOT});
}

function doorGroups(){
  const doors = N.map((x, i) => i).filter(i => N[i].d);
  const equivs = N.map((x, i) => i).filter(i => N[i].e && !N[i].d);
  const restsOpen = i => N[i].o || N[i].ro.some(j => j !== i);
  const live = doors.filter(i => N[i].l), rest = doors.filter(i => !N[i].l);
  const open = rest.filter(restsOpen), sealed = rest.filter(i => !restsOpen(i));
  const byN = (a, b) => (N[a].n < N[b].n ? -1 : 1);
  return {live: live.sort(byN), open: open.sort(byN), sealed: sealed.sort(byN), equivs: equivs.sort(byN)};
}
function routeCard(i){
  const x = N[i];
  const ro = x.ro.filter(j => j !== i);
  return `<div class="card"><div class="title"><a href="${viewHash('door', x.n)}">${esc(x.n)}</a></div>
    <div class="meta">${areaTag(i)}${badges(x)} <a href="${viewHash('route', x.n)}">route page</a> · uses ${USES[i].length} frozen statement${USES[i].length === 1 ? '' : 's'}${ro.length ? ' · rests on open ' + ro.map(j => chip(j)).join('') : ''}</div>
    ${stmtPre(x, 8)}</div>`;
}
function vRoutes(){
  const g = doorGroups();
  for (const k of ['live', 'open', 'sealed', 'equivs']) g[k] = g[k].filter(inArea);
  const proofs = [...g.live, ...g.open, ...g.sealed].filter(i => !N[i].o && !N[i].h.length && !N[i].ro.length);
  M().innerHTML = `<h2>Level 1 · Every route to RH</h2>
    <p class="sub">A door concludes <code>RiemannHypothesis</code>, the thesis RH, the leaf, or <code>ζ s ≠ 0</code>. When a door is sealed, its explicit hypotheses are exactly what that route still needs. Click a door to open it.</p>
    ${proofs.length ? `<div class="card" style="border-color:var(--open)"><b>Sealed doors with no hypotheses and no open input:</b> ${proofs.map(i => chip(i)).join('')}</div>` : ''}
    <div class="kpi"><div><b>${g.live.length}</b>live</div><div><b>${g.open.length}</b>rest on open</div><div><b>${g.sealed.length}</b>sealed reductions</div><div><b>${g.equivs.length}</b>equivalences</div></div>
    <h3>Live (${g.live.length}) — the root reaches these</h3>${g.live.map(routeCard).join('')}
    <h3>Open or resting on open (${g.open.length})</h3>${g.open.map(routeCard).join('') || '<p class="note">None.</p>'}
    <h3>Sealed reductions (${g.sealed.length}) — proof closed; the hypotheses are the gap</h3>${g.sealed.map(routeCard).join('')}
    <h3>Equivalences with RH (${g.equivs.length})</h3>${g.equivs.map(i => `<div class="card"><div class="title">${chip(i, {full: true})}</div><div class="meta">${badges(N[i])}</div><div class="goal"><pre>${esc(N[i].c)}</pre></div></div>`).join('')}`;
}

function treeHTML(i, depth, seen, budget){
  const x = N[i];
  const kids = x.dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const again = seen.has(i);
  seen.add(i);
  let h = `<li><span class="tog" data-t="${i}">${kids.length && !again ? (depth > 0 ? '▾' : '▸') : '·'}</span>${chip(i)}`;
  if (again && kids.length) h += ` <span class="seen">(shown above)</span>`;
  if (kids.length && !again){
    if (depth > 0 && budget.n > 0){ budget.n -= kids.length; h += '<ul>' + kids.map(k => treeHTML(k, depth - 1, seen, budget)).join('') + '</ul>'; }
    else h += `<ul data-lazy="${i}" hidden></ul>`;
  }
  return h + '</li>';
}
function wireTree(el){
  el.addEventListener('click', ev => {
    const t = ev.target.closest('.tog'); if (!t) return;
    ev.stopPropagation();
    const li = t.parentElement; const ul = li.querySelector(':scope > ul'); if (!ul) return;
    if (ul.dataset.lazy){ const i = +ul.dataset.lazy; delete ul.dataset.lazy; const kids = N[i].dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1); ul.innerHTML = kids.map(k => treeHTML(k, 0, new Set(), {n: 0})).join(''); }
    ul.hidden = !ul.hidden; t.textContent = ul.hidden ? '▸' : '▾';
  }, true);
}
function neighbourhood(i, depth, cap, dir){
  const seen = new Map([[i, 0]]); const q = [i];
  while (q.length){
    const v = q.shift(); const d = seen.get(v); if (d >= depth) continue;
    const nb = dir === 'up' ? RD[v] : N[v].dp;
    for (const w of nb) if (!seen.has(w)){ if (seen.size >= cap) return {ids: [...seen.keys()], capped: true}; seen.set(w, d + 1); q.push(w); }
  }
  return {ids: [...seen.keys()], capped: false};
}
function vDoor(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  const ro = x.ro.filter(j => j !== i);
  let depth = +(sessionStorage.getItem('depth') || 2);
  const inst = h => /^\(inst|^\[/.test(h);
  const uses = USES[i].slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const usesNs = {};
  uses.forEach(j => (usesNs[N[j].ns] = usesNs[N[j].ns] || []).push(j));
  M().innerHTML = `<div class="note"><a href="#/routes">Routes</a> ›</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${areaTag(i)}${badges(x)} <span class="note">${esc(x.m)}</span> · <a href="${viewHash('route', x.n)}">route page</a></div>
    <p class="sub" style="margin-top:8px">${x.o ? 'This door is itself open: its proof uses <code>sorry</code>.' : x.it ? `Intake, not frozen: proved in Lean from <code>${esc(x.f)}</code>${x.h.length ? ', so these hypotheses are exactly what this route still needs' : ', with no hypotheses'}.` : ro.length ? 'Sealed, but its proof reaches open statements: ' + ro.map(j => chip(j)).join('') : x.h.length ? 'Sealed: its proof is closed, so these hypotheses are exactly what this route still needs.' : 'Sealed with no hypotheses.'}</p>
    <h3>Missing inputs (${x.h.length})</h3>
    <div class="inputs">${x.h.map(h => `<div class="input${inst(h) ? ' inst' : ''}"><div class="k">hypothesis</div><pre>${esc(h)}</pre></div>`).join('') || '<p class="note">None.</p>'}</div>
    <div class="goal" style="margin-top:10px"><pre>⊢ ${esc(x.c)}</pre></div>
    ${x.en ? `<p class="prose" style="margin-top:12px">${prose(x.en)} <span class="note">(nodes.yaml)</span></p>` : ''}
    <h3>What its proof uses</h3>
    <div><div><div class="note" style="margin-bottom:4px">Direct-use tree (click ▸ to expand)</div><div class="tree card" id="tree"><ul>${treeHTML(i, 2, new Set(), {n: 200})}</ul></div></div>
    <div><div class="note" style="margin-bottom:4px">Everything it reaches (${uses.length}), by namespace</div><div class="card">${Object.keys(usesNs).sort().map(k => `<details><summary><code>${esc(k)}</code> <span class="note">${usesNs[k].length}</span></summary>${usesNs[k].map(j => chip(j, {label: short(N[j].n)})).join('')}</details>`).join('') || '<span class="note">No frozen statements.</span>'}</div></div></div>
    <h3>Focused graph</h3>
    <div class="gtools">Depth: ${[1, 2, 3, 99].map(d => `<button class="btn ${d === depth ? 'on' : ''}" data-depth="${d}">${d === 99 ? 'all' : d}</button>`).join('')}<span id="gnote"></span></div>
    <div class="gbox" id="g"></div>`;
  wireTree(document.getElementById('tree'));
  const draw = () => {
    const {ids, capped} = neighbourhood(i, depth, 150, 'down');
    drawGraph(document.getElementById('g'), ids, {focus: i, more: capped ? 'Capped at 150 statements: lower the depth or open a box.' : ''});
    document.getElementById('gnote').textContent = `${ids.length} statements`;
  };
  M().querySelectorAll('[data-depth]').forEach(b => b.onclick = () => { depth = +b.dataset.depth; try { sessionStorage.setItem('depth', depth); } catch (e) {} M().querySelectorAll('[data-depth]').forEach(c => c.classList.toggle('on', +c.dataset.depth === depth)); draw(); });
  draw();
  if (SEL === null){ SEL = i; renderSide(); }
}
function vNode(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  const up = RD[i].slice(0, 40), down = x.dp;
  const ids = [...new Set([i, ...up, ...down])];
  const layer = new Map(); ids.forEach(v => layer.set(v, 1)); up.forEach(v => layer.set(v, 0)); down.forEach(v => layer.set(v, 2)); layer.set(i, 1);
  // a statement that is both a dependent and a dependency cannot happen in a DAG; keep the focus alone in the middle
  M().innerHTML = `<div class="note"><a href="#/ns/${enc(x.ns)}">${esc(x.ns)}</a> ›</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${badges(x)}</div>
    <h3>Neighbourhood</h3><div class="gtools">Top: statements that use it (${RD[i].length}${RD[i].length > 40 ? ', first 40 shown' : ''}). Middle: this statement. Bottom: what it uses (${down.length}).</div>
    <div class="gbox" id="g"></div>
    <h3>Statement</h3><div class="card">${stmtPre(x)}</div>
    ${x.ub.length ? `<h3>Routes that use it (${x.ub.length})</h3><div>${x.ub.map(j => chip(j)).join('')}</div>` : `<p class="note">${x.d || x.e ? '' : 'No route uses this statement (loose).'}</p>`}`;
  drawGraph(document.getElementById('g'), ids, {layer, focus: i});
  if (SEL === null){ SEL = i; renderSide(); }
}
function vMissing(name){ M().innerHTML = `<h2>Not found</h2><p class="sub">No frozen statement named <code>${esc(name)}</code> in this build.</p>`; }

const top2 = n => n.startsWith('RH.') ? n.split('.').slice(0, 2).join('.') : n.split('.')[0];
function nsStats(ids){
  let st = 0, dr = 0, used = 0, loose = 0, op = 0;
  ids.forEach(i => { const x = N[i]; st++; if (x.d || x.e) dr++; else if (x.ub.length) used++; else loose++; if (x.o) op++; });
  return {st, dr, used, loose, op};
}
function vNs(arg){
  const groups = {};
  N.forEach((x, i) => { if (inArea(i)) (groups[top2(x.ns || x.n)] = groups[top2(x.ns || x.n)] || []).push(i); });
  if (arg){
    const ids = N.map((x, i) => i).filter(i => N[i].ns === arg || N[i].ns.startsWith(arg + '.'));
    const sub = {};
    ids.forEach(i => (sub[N[i].ns] = sub[N[i].ns] || []).push(i));
    const s = nsStats(ids);
    M().innerHTML = `<div class="note"><a href="#/ns">Namespaces</a> ›</div><h2 class="mono" style="font-size:17px">${esc(arg)}</h2>
      <div class="kpi"><div><b>${s.st}</b>statements</div><div><b>${s.dr}</b>doors / ≡</div><div><b>${s.used}</b>used by a route</div><div><b>${s.loose}</b>loose</div><div><b>${s.op}</b>open</div></div>
      ${Object.keys(sub).sort().map(k => { const t = nsStats(sub[k]); return `<div class="card"><div class="title">${esc(k)}</div><div class="meta">${t.st} statements · ${t.dr} doors · ${t.used} used · ${t.loose} loose${t.op ? ` · ${t.op} open` : ''}</div>
        ${sub[k].sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(j => chip(j, {label: short(N[j].n)}) + (isLoose(N[j]) ? '<span class="badge b-loose">loose</span>' : '')).join('')}</div>`; }).join('')}
      ${ids.length <= 60 ? '<h3>Graph</h3><div class="gbox" id="g"></div>' : `<p class="note">${ids.length} statements: graph not drawn; open a statement for its neighbourhood.</p>`}`;
    if (ids.length <= 60) drawGraph(document.getElementById('g'), ids, {});
    return;
  }
  const keys = Object.keys(groups).map(k => [k, nsStats(groups[k])]).sort((a, b) => b[1].st - a[1].st);
  M().innerHTML = `<h2>Namespaces</h2><p class="sub">Statements grouped by namespace. “Used” counts non-door statements some route's proof reaches; “loose” are the ones no route uses (ROUTES.md §4). Click a row.</p>
    <div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>namespace</th><th class="num">statements</th><th class="num">doors / ≡</th><th class="num">used</th><th class="num">loose</th><th class="num">open</th></tr></thead><tbody>
    ${keys.map(([k, s]) => `<tr class="ns-top" onclick="go('ns','${esc(k)}')"><td><code>${esc(k)}</code></td><td class="num">${s.st}</td><td class="num">${s.dr}</td><td class="num">${s.used}</td><td class="num">${s.loose || ''}</td><td class="num" style="color:var(--open)">${s.op || ''}</td></tr>`).join('')}
    </tbody></table></div>`;
}
function vLoose(){
  const ids = N.map((x, i) => i).filter(i => isLoose(N[i]) && inArea(i));
  const g = {};
  ids.forEach(i => (g[top2(N[i].ns || N[i].n)] = g[top2(N[i].ns || N[i].n)] || []).push(i));
  const keys = Object.keys(g).sort((a, b) => g[b].length - g[a].length);
  M().innerHTML = `<h2>Loose statements</h2><p class="sub">${ids.length} non-door statements that no route's proof reaches: to be wired into a route or explained (ROUTES.md §4).</p>
    ${keys.map(k => `<details class="card"><summary><code>${esc(k)}</code> <span class="note">${g[k].length}</span></summary><div style="margin-top:6px">${g[k].sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(j => chip(j, {label: N[j].n.replace(k + '.', '')})).join('')}</div></details>`).join('')}`;
}
function vSearch(q){
  qEl.value = q;
  const ql = q.toLowerCase();
  const hits = N.map((x, i) => i).filter(i => inArea(i) && (N[i].n.toLowerCase().includes(ql) || N[i].sc === ql));
  hits.sort((a, b) => { const sa = short(N[a].n).toLowerCase().startsWith(ql) ? 0 : 1, sb = short(N[b].n).toLowerCase().startsWith(ql) ? 0 : 1; return sa - sb || (N[a].n < N[b].n ? -1 : 1); });
  M().innerHTML = `<h2>Search: <code>${esc(q)}</code></h2><p class="sub">${hits.length} statement${hits.length === 1 ? '' : 's'} whose name contains it${hits.length > 300 ? ' (first 300 shown)' : ''}.</p>
    ${hits.slice(0, 300).map(i => `<div class="card" style="padding:8px 12px"><div>${chip(i, {full: true})} ${badges(N[i])}</div><div class="note mono" style="margin-top:2px">⊢ ${esc(cut(N[i].c, 200))}</div></div>`).join('')}`;
}

// ---------- areas ----------
function areaLegend(cur){
  return `<div class="aleg"><a href="#/areas" class="${cur === -1 ? 'on' : ''}">All areas <span class="note">${N.length}</span></a>` +
    AREAS.map((a, k) => `<a href="#/areas/${enc(a)}" class="${cur === k ? 'on' : ''}">${areaDot(k)}${esc(a)} <span class="note">${AIDX[k].length}</span></a>`).join('') + '</div>';
}
function vAreas(arg){
  const k = AREAS.indexOf(arg);
  if (k < 0){
    const tot = N.length;
    M().innerHTML = `<h2>Areas of mathematics</h2><p class="sub">Each statement is placed by its Lean namespace through one table in <code>scripts/viewer.py</code> (longest prefix wins; the rest is “Other”). The area is a reading aid from the name; it says nothing about status. Use the selector in the header to filter every list and dim the graphs.</p>
      <div class="abar">${AREAS.map((a, j) => `<span style="width:${100 * AIDX[j].length / tot}%;background:${acol(j)}" title="${esc(a)}: ${AIDX[j].length}"></span>`).join('')}</div>
      ${areaLegend(-1)}
      <div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>area</th><th class="num">statements</th><th class="num">doors / ≡</th><th class="num">open</th><th class="num">live</th><th class="num">loose</th></tr></thead><tbody>
      ${AREAS.map((a, j) => { const ids = AIDX[j]; return `<tr class="ns-top" onclick="go('areas','${esc(a)}')"><td>${areaDot(j)} ${esc(a)}</td><td class="num">${ids.length}</td><td class="num">${ids.filter(i => N[i].d || N[i].e).length}</td><td class="num" style="color:var(--open)">${ids.filter(i => N[i].o).length || ''}</td><td class="num">${ids.filter(i => N[i].l).length || ''}</td><td class="num">${ids.filter(i => isLoose(N[i])).length || ''}</td></tr>`; }).join('')}
      </tbody></table></div>`;
    return;
  }
  const ids = AIDX[k];
  const sub = {};
  ids.forEach(i => (sub[N[i].ns] = sub[N[i].ns] || []).push(i));
  const doors = ids.filter(i => N[i].d || N[i].e);
  M().innerHTML = `<div class="note"><a href="#/areas">Areas</a> ›</div><h2>${areaDot(k)} ${esc(AREAS[k])}</h2>${areaLegend(k)}
    <div class="kpi"><div><b>${ids.length}</b>statements</div><div><b>${doors.length}</b>doors / ≡</div><div><b>${ids.filter(i => N[i].o).length}</b>open</div><div><b>${ids.filter(i => N[i].l).length}</b>live</div><div><b>${Object.keys(sub).length}</b>namespaces</div></div>
    ${doors.length ? `<h3>Doors in this area</h3><div>${doors.sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(i => chip(i)).join('')}</div>` : ''}
    <h3>Namespaces</h3>${Object.keys(sub).sort((a, b) => sub[b].length - sub[a].length).map(n => `<details class="card"><summary><code>${esc(n)}</code> <span class="note">${sub[n].length}</span></summary><div style="margin-top:6px">${sub[n].sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(j => chip(j, {label: short(N[j].n)})).join('')}</div></details>`).join('')}`;
}

// ---------- route pages ----------
// A route is a door (or an equivalence with RH). Everything shown is read from routes.jsonl / graph.jsonl:
// the door's own open/sealed flag, its explicit hypotheses (Lean binders, which carry no status of their own),
// the open statements its proof reaches, and the statements it uses (routes.jsonl used_by_doors, inverted).
function routeList(){
  const doors = N.map((x, i) => i).filter(i => N[i].d);
  const eqs = N.map((x, i) => i).filter(i => N[i].e && !N[i].d);
  return {doors, eqs};
}
function routeRow(i){
  const x = N[i], ro = x.ro.filter(j => j !== i), u = USES[i];
  const uo = u.filter(j => N[j].o).length;
  return `<tr class="ns-top" onclick="go('route','${esc(x.n).replace(/'/g, "\\'")}')"><td>${areaDot(x.ar)} <a href="${viewHash('route', x.n)}">${esc(x.n)}</a></td>
    <td>${x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>'}${x.l ? '<span class="badge b-live">live</span>' : ''}${x.e && !x.d ? '<span class="badge b-equiv">≡ RH</span>' : ''}</td>
    <td class="num">${x.h.length}</td><td class="num">${u.length}</td><td class="num" style="color:var(--open)">${ro.length || ''}</td><td class="num">${uo || ''}</td></tr>`;
}
function vRouteIndex(){
  const {doors, eqs} = routeList();
  const byN = (a, b) => (N[a].n < N[b].n ? -1 : 1);
  const live = doors.filter(i => N[i].l).sort(byN);
  const rest = doors.filter(i => !N[i].l);
  const rOpen = rest.filter(i => N[i].o || N[i].ro.some(j => j !== i)).sort(byN);
  const rSealed = rest.filter(i => !(N[i].o || N[i].ro.some(j => j !== i))).sort(byN);
  const head = '<thead><tr><th>route (door)</th><th>status</th><th class="num">hyps</th><th class="num">uses</th><th class="num">open reached</th><th class="num">open used</th></tr></thead>';
  const tbl = ids => { ids = ids.filter(inArea); return ids.length ? `<div class="card" style="padding:4px 6px;overflow-x:auto"><table>${head}<tbody>${ids.map(routeRow).join('')}</tbody></table></div>` : '<p class="note">None in this area.</p>'; };
  M().innerHTML = `<h2>Route pages</h2><p class="sub">One page per door: its statement, hypotheses, the open statements it rests on, and every statement it uses. Reach a page by <code>#route=&lt;door name&gt;</code>. ${AF >= 0 ? `Filtered to <b>${esc(AREAS[AF])}</b> (by the door's own area).` : ''}</p>
    <div class="kpi"><div><b>${doors.length}</b>routes (doors)</div><div><b>${live.length}</b>live</div><div><b>${rOpen.length}</b>rest on open</div><div><b>${rSealed.length}</b>sealed reductions</div><div><b>${eqs.length}</b>equivalences with RH</div></div>
    <h3>Live (${live.length}) — the root reaches these</h3>${tbl(live)}
    <h3>Open or resting on open (${rOpen.length})</h3>${tbl(rOpen)}
    <h3>Sealed reductions (${rSealed.length})</h3>${tbl(rSealed)}
    <h3>Equivalences with RH (${eqs.length})</h3>${tbl(eqs.sort(byN))}`;
}
function vRoute(name){
  if (!name) return vRouteIndex();
  const i = BY.get(name);
  if (i === undefined || !(N[i].d || N[i].e)) return vMissing(name);
  const x = N[i], ro = x.ro.filter(j => j !== i);
  const byN = (a, b) => (N[a].n < N[b].n ? -1 : 1);
  const uses = USES[i].slice().sort(byN);
  const uOpen = uses.filter(j => N[j].o), uSealed = uses.filter(j => !N[j].o);
  const inst = h => /^\(inst|^\[/.test(h);
  const liveOpen = N.map((y, j) => j).filter(j => N[j].l && N[j].o);
  const perArea = AREAS.map((a, k) => [k, uses.filter(j => N[j].ar === k).length]).filter(t => t[1]).sort((a, b) => b[1] - a[1]);
  const doors = routeList().doors.sort(byN);
  const pos = doors.indexOf(i);
  M().innerHTML = `<div class="note"><a href="#route=">Route pages</a> ›</div>
    <h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${areaTag(i)}${badges(x)} <span class="note">${esc(x.m)}</span></div>
    ${x.l ? `<div class="livebanner"><b>Live route.</b> <code>RH.riemann_hypothesis</code> reaches this statement, so <code>lake build FinalCheck</code> depends on it.
      ${liveOpen.length ? `The open statement${liveOpen.length > 1 ? 's' : ''} on the live path: ${liveOpen.map(j => chip(j)).join('')}` : 'No open statement on the live path.'}</div>` : ''}
    <p class="sub" style="margin-top:8px">${x.o ? 'This route\'s door is itself open: its proof uses <code>sorry</code>.' : ro.length ? 'The door is sealed, but its proof reaches open statements (below).' : x.h.length ? 'The door is sealed and reaches no open statement, so its hypotheses are exactly what this route still needs.' : 'Sealed, no hypotheses, reaches no open statement.'}</p>
    <h3>Door statement</h3><div class="card">${stmtPre(x)}</div>
    ${x.en ? `<p class="prose">${prose(x.en)} <span class="note">(nodes.yaml)</span></p>` : ''}
    <h3>Hypotheses (${x.h.length})</h3>
    <p class="note">These are the door's explicit Lean binders: what a caller must supply. Binders carry no status in the jsonl; status attaches to statements, listed next.</p>
    <div class="inputs">${x.h.map(h => `<div class="input${inst(h) ? ' inst' : ''}"><div class="k">${inst(h) ? 'instance' : 'hypothesis'}</div><pre>${esc(h)}</pre></div>`).join('') || '<p class="note">None.</p>'}</div>
    <h3>Open statements this route rests on (${ro.length + (x.o ? 1 : 0)})</h3>
    <div>${(x.o ? [i] : []).concat(ro).map(j => chip(j)).join('') || '<span class="note">None: no open statement is reached.</span>'}</div>
    <h3>Statements it uses (${uses.length}): ${uSealed.length} sealed, ${uOpen.length} open</h3>
    ${perArea.length ? `<div class="abar">${perArea.map(([k, n]) => `<span style="width:${100 * n / uses.length}%;background:${acol(k)}" title="${esc(AREAS[k])}: ${n}"></span>`).join('')}</div>
      <div class="aleg">${perArea.map(([k, n]) => `<a href="#/areas/${enc(AREAS[k])}">${areaDot(k)}${esc(AREAS[k])} <span class="note">${n}</span></a>`).join('')}</div>` : ''}
    ${uOpen.length ? `<div class="sec" style="font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase">Open (${uOpen.length})</div><div>${uOpen.map(j => chip(j)).join('')}</div>` : ''}
    <div class="sec" style="font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase;margin-top:8px">Sealed (${uSealed.length})</div>
    <div>${uSealed.map(j => chip(j)).join('') || '<span class="note">None: the door uses no other frozen statement.</span>'}</div>
    <div class="gtools" style="margin-top:14px"><a class="btn" href="${viewHash('door', x.n)}">Tree and graph view</a>
      ${pos > 0 ? `<a class="btn" href="${viewHash('route', N[doors[pos - 1]].n)}">&larr; previous route</a>` : ''}${pos >= 0 && pos < doors.length - 1 ? `<a class="btn" href="${viewHash('route', N[doors[pos + 1]].n)}">next route &rarr;</a>` : ''}</div>`;
  if (SEL === null){ SEL = i; renderSide(); }
}

function render(){
  const {view, arg, sel} = parseHash();
  const ns = sel !== null ? BY.get(sel) : undefined;
  SEL = ns === undefined ? null : ns;
  document.querySelectorAll('#nav a').forEach(a => a.classList.toggle('on', a.dataset.v === view || (view === 'door' && a.dataset.v === 'routes') || (view === 'route' && a.dataset.v === 'route')));
  if (view !== 'search') qEl.value = '';
  const sy = window.scrollY, same = render.last === view + '/' + arg + '/' + AF;
  render.last = view + '/' + arg + '/' + AF;
  if (!same || !sel){
    ({live: vLive, routes: vRoutes, door: () => vDoor(arg), node: () => vNode(arg), ns: () => vNs(arg), loose: vLoose, search: () => vSearch(arg), legend: vLegend, areas: () => vAreas(arg), route: () => vRoute(arg)}[view] || vLive)();
    if (!same) window.scrollTo(0, 0);
  } else {
    // same view, new selection: just refresh highlights
    document.querySelectorAll('#main .nd').forEach(g => g.classList.toggle('sel', +g.dataset.i === SEL));
    document.querySelectorAll('#main .chip[data-i]').forEach(c => c.classList.toggle('sel', +c.dataset.i === SEL));
    window.scrollTo(0, sy);
  }
  renderSide();
  if (SEL !== null && window.innerWidth <= 1000 && same) document.getElementById('side').scrollIntoView({behavior: 'smooth'});
}
const afEl = document.getElementById('af');
afEl.innerHTML = '<option value="-1">All areas</option>' + AREAS.map((a, k) => `<option value="${k}">${esc(a)} (${AIDX[k].length})</option>`).join('');
afEl.value = String(AF);
afEl.addEventListener('change', () => {
  AF = +afEl.value;
  try { sessionStorage.setItem('area', AF); } catch (e) {}
  render();
});
render();

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
