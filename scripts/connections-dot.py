import collections
# nodes: key -> (label, flags)  flags: R restatement, G sealed, g partially sealed
N = {
 # --- proposed connections to explore (Tom, 2026-10-26; LIVE_PROOF.md §0.4) ---
 'Front': ("the front: height below which the\nlevel's zeros are L(eta)'s (5.2, 10.5, >20)\nlaw in p: NOT WRITTEN", ''),
 'WardId': ("the Ward identity: photon-eigenvalue subtraction\n= Grassmann counterterm = level renormalisation\n'same subtraction in three coats, not written'", ''),
 'GrossW': ("Gross-Waldspurger: the level weights w_f\n= central values L(f x theta_eta, 1) (up to factors)\nmeasured 10-18, script missing, no Lean", ''),
 'Krein7': ("the thesis's Krein space Pi_7 at 167\n(energy form <x,Sy>, golden pair across the sign)\nvs the pencil Pi_1: relation not written", ''),
 'JointLimit': ("the (p,k) joint limit of level and weight\n(thesis receipts 220/221: where the pole and\nthe archimedean term first appear)", ''),
 'Six': ("the coincidence of 6: sextic gain 1/6, motive line 7/12,\nsix units of Z[omega], mass sum w_f = 6\n(one object or not: untested)", ''),

 'DualSide': ("the level's dual side\nD(n) = <P, B(n) W P>\n(vanishes below N = p/|D|)", ''),
 'Fricke': ("Fricke / Atkin-Lehner\ninvolution W = B_p(p)", ''),
 'Poisson': ("Poisson dual of the\nHom lattices L_ij", ''),
 'PhotonTarget': ("photon tower's dual correction\nand target Lambda_b", ''),
 'Leta0': ("L(eta0) (conductor 3)\nL_* = L(eta0)*E", ''),
 'RenormLevel': ("renormalised level R = F + ...\n(and its inverses 1/R_k)", ''),
 'ZeroCount': ("eta level's zero count\nto height 40 (39/40/41)", ''),
 'ConductorForm': ("conductor form of the level\nconductor q/N0 = |D| ~ 108\n[sealed: F_eq_conductor_form]", 'G'),
 'ScatChannel': ("level-p Eisenstein scattering\nchannel's phase correction (W1)", ''),
 'CharEta2': ("character with eta-bar^2 != 1\n(cubic orthogonality)", ''),
 'RowS': ("eta row S(n) = <P_eta, B(n) P_eta>\nand its Dirichlet/Moebius inverse\n(near-band deficit)", ''),
 'Aeta': ("6*a_eta(n), n < N\n(Deuring window)", ''),
 'InvL': ("1/L(eta): coefficients,\nvon Mangoldt = Lambda_eta,\nOpenAI's c=0 signal", 'g'),
 'Fk': ("forward level F_k\n[sealed: strip_tendsto]", 'G'),
 'Leta': ("L(eta), cubic character\nconductor 108", ''),
 'LevelZeros': ("zeros of the levels\n[sealed: Hurwitz local form,\nbrandt_rows_zeroFree_iff]", 'G'),
 'Photon': ("the photon (all-ones vector)\n= Eisenstein eigenvector sigma_1(n)", ''),
 'Pole': ("the pole of zeta(s)zeta(s-1)\n(of zeta)", ''),
 'PencilPi1': ("pencil Pi_1 space (metric)\none negative direction\n[sealed: Brandt positivity]", 'G'),
 'WindowForm': ("window form Q = arch - comb\n(pole-free Weil form;\nkappa = # negative squares)", ''),
 'KappaEvery': ("kappa(arch - comb) = 1\non every window\nRESTATEMENT (Weil criterion)", 'R'),
 'CombTrunc': ("comb truncated short of\nthe test functions' reach", ''),
 'PencilPoly': ("pencil polynomial 1 - t x + n x^2\n= local Euler/Hecke factor,\nWard factor E", ''),
 'EichlerSelberg': ("Eichler-Selberg weight-k\nelliptic weights;\nRamanujan range t^2 < 4n", ''),
 'GrossSum': ("Gross-weighted family sum\nSum w_f W_L(f)", ''),
 'LevelExpl': ("the level's explicit formula\n(finite-height zero sum)\n[pieces sealed; formula in waves 2-3]", 'g'),
 'LeeYang': ("roots on |p^(1/2-s)| = 1\n(Lee-Yang, GraphRH)", ''),
 'LevelDet': ("level determinant\ndet(I - u B_q + q u^2)", ''),
 'ArchWeight': ("Weil archimedean weight\n(level's factor X^s Gamma(s))", ''),
 'RS': ("Riemann-Siegel phase velocity\n2 theta' + log pi", ''),
 'Throat': ("throat measure |Gamma(1/4+it/2)|^2\n(Fourier side 1/sqrt(cosh))", ''),
 'HeatMellin': ("Mellin transform of the\ndilated heat state", ''),
 'SumWeil': ("W_0 + W_eta + W_eta-bar\n(Weil form of zeta_H)", ''),
 'Golden': ("golden / pentagonal / quasicrystal\nstructures (Q(zeta_5), E8->H4,\ngolden Hecke block)", ''),
 'Probe': ("OpenAI's probe\n(every length free)", ''),
 'ThetaStar': ("theta* ~ 0.8749571\n(OpenAI's 7/8)", ''),
 'DBN': ("de Bruijn-Newman\nLambda <= 9/128", ''),
 'Jensen': ("Jensen polynomials J^(d,n)\nhyperbolic", ''),
 'HB': ("Hermite-Biehler domination of\nthe Fricke pair below Re s = 1\nRESTATEMENT (vacuous)", 'R'),
 'RH': ("RH\n[sealed: reduction to zeta != 0\non Re s > 1/2, the open leaf]", 'g'),
 'MP': ("Mellin-Parseval\nself-convolution of a level", ''),
 'ArgPrinciple': ("argument principle on a\nrectangle (Mathlib only)\n[sealed]", 'G'),
 'Cert': ("per-level certificate:\nevery zero below the height\nis on the line", ''),
 'DualRemainder': ("the level's dual remainder\n1 + R(2-s)\n[Lambda_S != 0 left: sealed]", 'g'),
 'KappaOne': ("KappaOne (ghosted form, <= 1\nnegative square) at every level\nRESTATEMENT", 'R'),
 'PhotonTower': ("symmetric photon tower:\nexistence fields (PreTower)\nRESTATEMENT", 'R'),
 'PosRemainder': ("remainder positive on every\nwindow, uniform in p\n(= archimedean transfer W1)", 'O'),
 'CollidedPairs': ("collided pairs: an L zero next to\na Ward zero of E, above the front", ''),

 'ZetaXi': ("zeta's entire completion xi = s(s-1)Lambda0 + 1\n(zero sum on rectangles, sealed)", ''),
 'WeilRect': ("Weil's criterion on rectangles\n(pairing >= 0 <=> zeros on the line)", ''),
 'HSP': ("self-adjoint A >= 1/4\n(HSP mechanism)", ''),
 'Transport': ("positivity transport\n(limits of A >= 1/4 / of positive forms)", ''),
 'Walk': ("walk eigenvalue q^s + q^(1-s)\n(band 2 sqrt q <=> Re s = 1/2)", ''),
 'EulerDoor': ("partial Euler products of zeta on Re s > 1/2\n(provably cannot converge: the pole)", ''),
 'DeepRHchi': ("pole-free Deep RH, L(s,chi), chi != 1\n(prime series converges on the line)", ''),
 'DeepRHzeta': ("pole-corrected Deep RH for zeta\n(prod(1-p^-s) exp(int kernel) converges)", ''),
 'Edge': ("edge K-Bessel k_nu\n((x/2)^nu k_nu -> Gamma(nu))", ''),
 'ZetaLowStrip': ("zeta < 0 on (0,1)\n(no exceptional real zero)", ''),
 'Hodge167': ("W-odd part = golden pair at 167\n(twisted form -12 I; index ~ p/24)", ''),

 'Unit10': ("thesis Frobenius charpoly, photon operator,\nheight Gram (unit 10, sealed 2026-10-30)", ''),
 'BandBase': ("band base x <= 2.99: hdelta, hS proved;\nhM open (margin 2.5e-8)", ''),
 'LowRung': ("prime-free rung x < 2: hM margin\n0.06 at 1.5, 1e-3 at 1.99", ''),
 'SharpGap': ("strict Polya gap Var/8 < E on every window\n(thesis: <=> RH)", ''),
 'GroundState': ("ground state of the window form:\nits transform vanishes at gamma_1 (2e-5), gamma_2, gamma_3", ''),
}
# rows: n, from, to, type, text(<=12 words), where, edgelabel suffix
R = [
('E1','CollidedPairs','Front','X',"PROPOSED: a law for the front in p from the level error, the Gross weights and the Ward zeros","to explore; cached levels; LIVE_PROOF §0.4 item 1"),
('E1b','Front','LevelZeros','X',"PROPOSED: the front law gives the heights H_k any tower needs","LIVE_PROOF §0.4 item 1"),
('E2','Photon','WardId','X',"PROPOSED: write the Ward identity on the photon line (exact Dirichlet-series identity)","§7.5 step 3, §7.9; LIVE_PROOF §0.4 item 2"),
('E2b','WardId','RenormLevel','X',"PROPOSED: the same subtraction as PhotonRenorm","LIVE_PROOF §0.4 item 2"),
('E2c','WardId','InvL','X',"PROPOSED: the counterterm side = the inverse object (bit 5)","LIVE_PROOF §0.4 item 2"),
('E3','GrossSum','GrossW','X',"PROPOSED: w_f >= 0 and one root number as a theorem about central values, not a field","LIVE_PROOF §0.4 item 3"),
('E4','Krein7','PencilPi1','X',"PROPOSED: which Krein metric, and where the Fricke sign sector sits (generator test part D)","§7.12.15; LIVE_PROOF §0.4 item 4"),
('E5','EichlerSelberg','JointLimit','X',"PROPOSED: the joint (p,k) limit against the dual-side conductor result","§7.12.10 (ii); LIVE_PROOF §0.4 item 5"),
('E5b','JointLimit','ConductorForm','X',"PROPOSED: does the joint limit reproduce arch_108 where the weight aspect alone failed","LIVE_PROOF §0.4 item 5"),
('E6','Six','GrossSum','X',"PROPOSED: is the 6 of the mass, the sextic gain and the motive line one object","§7.5 hints; LIVE_PROOF §0.4 item 6"),
('E6b','Six','Probe','X',"PROPOSED: the sextic gain 1/6","LIVE_PROOF §0.4 item 6"),

(1,'DualSide','Fricke','T',"dual side equals Fricke involution acting by x -> -x","CMStripLevel.fricke, levelCoeff_fricke; DualCancel"),
(2,'Poisson','Fricke','C',"Poisson dual of each lattice is Fricke partner; exact, 225 pairs","sage/70_poisson_dual_is_fricke.sage"),
(3,'PhotonTarget','Leta0','T',"photon dual correction equals L(eta0,s-1) times conductor power","PhotonLevelSignal.norm_F_sub_R_le"),
(4,'RenormLevel','Leta0','S',"renormalised level tends to L_*; tower existence carries a sorry","PhotonRenorm; photon_renorm.sage"),
(5,'ZeroCount','ConductorForm','C',"eta level zero count matches conductor 108, not p","forward_zeros/RESULTS.md T2"),
(6,'DualSide','ConductorForm','T',"D vanishing gives conductor |D| form (proved); its remainder open","DualConductor.F_eq_conductor_form; level_explicit"),
(7,'ScatChannel','ConductorForm','T',"scattering channel phase correction is its own conductor divergence","ScatteringChannel.delta_residual_le"),
(8,'DualSide','CharEta2','T',"D vanishes on the window iff eta-bar^2 != 1","DualCancel.B_char_eq_zero"),
(9,'DualSide','Photon','T',"cancelled dual leaves no real-character weight; zeta comes from photon","DualCancel.main_weight_real_char_eq_zero"),
(10,'RowS','Aeta','C',"S(n) equals 6 a_eta(n) for every n below N","brandt_rows; RowFamily.window"),
(11,'RowS','InvL','T',"Dirichlet inverse of the row on the window is 1/L(eta)","Window.inverse_window; vonMangoldtOf_window"),
(12,'RowS','InvL','C',"Moebius-inverted eta row matches OpenAI's c=0 signal of 1/L(eta)","brandt_rows/rows_inverse.py"),
(13,'RenormLevel','InvL','T',"inverses 1/R_k on Re s=3 tend to 1/L(eta)","HalfConnect.SignalTower.signalShift_tendsto"),
(14,'Fk','Leta','T',"F_k tends to L(eta) locally uniformly on Re s > 1/2","CMStrip.strip_tendsto; Hurwitz"),
(15,'LevelZeros','Leta','T',"each level zero is near an L(eta) zero or above front","FrontStrip, StrongFrontExp, photon_zero_pinned_eta0"),
(16,'Photon','Pole','T',"photon is the Eisenstein vector; pole of zeta(s)zeta(s-1)","BrandtTower.photon_eigen; PrincipalPhoton"),
(17,'Photon','PencilPi1','T',"photon is the pencil metric's one negative direction","WilsonPencil; pontryagin_index E"),
(18,'Pole','WindowForm','C',"pole is the Weil form's one negative square; kappa 1 for zeta","pontryagin_index A-C"),
(19,'KappaEvery','RH','P',"kappa = 1 on every window iff RH (Weil criterion)","LIVE_PROOF §7.12.6"),
(20,'WindowForm','CombTrunc','C',"kappa above RH value iff comb truncated short of reach","pontryagin_index D"),
(21,'PencilPoly','EichlerSelberg','C',"pencil polynomial generates Eichler-Selberg weights; positive range is Ramanujan","weight_aspect (1)"),
(22,'GrossSum','LevelExpl','N',"Gross-weighted family sum is not the level's explicit formula","weight_aspect (2); §7.12.10"),
(23,'PencilPi1','WindowForm','N',"no Gram correspondence between pencil space and window form","pontryagin_index F; gram_dual"),
(24,'PencilPoly','LeeYang','T',"Euler factor roots lie on |p^(1/2-s)|=1; Lee-Yang, GraphRH","PhotonRenorm.heckePoly_ne_zero; LeeYangPrimes; GraphRH"),
(25,'LevelDet','PencilPoly','T',"level determinant is a product of pencils (Bowen-Lanford)","BowenLanford; Corner.collective_plucker"),
(26,'LevelZeros','CollidedPairs','C',"off-line zeros of finite levels are collided pairs above front","PHOTON_RESULTS.md; §7.12.5"),
(27,'PencilPoly','Leta0','T',"Ward factor E is Hecke polynomials at 2, 3; L_* = L(eta0)E","PhotonRenorm.E_eq_photon_div_ward; WardGrassmann"),
(28,'ArchWeight','RS','T',"Weil archimedean weight equals Riemann-Siegel phase velocity (28a)","ArchimedeanJoin"),
(28,'ArchWeight','Throat','T',"Weil archimedean weight and throat measure, Fourier side positive (28b)","Throat"),
(29,'ArchWeight','HeatMellin','T',"level's X^s Gamma(s) is Mellin of dilated heat state","Archimedean.level_F_eq_mellin"),
(30,'PhotonTarget','Leta0','T',"photon target's Lambda_b is OpenAI's completed L, conductor 3","PhotonTargetEta0.completed_eq"),
(31,'SumWeil','WindowForm','P',"W_0 + W_eta + W_eta-bar is Weil form of zeta_H","LIVE_PROOF §7.5"),
(32,'RowS','Pole','N',"near-band deficit not paid by the pole (32a)","joint_weil"),
(32,'RowS','Golden','N',"nor by golden pair, icosian line or census (32b)","pentagonal_rows"),
(33,'Jensen','Leta','C',"Jensen polynomials hyperbolic for Xi, Lambda_eta, both rows","total_positivity D, A-C"),
(34,'HB','RH','N',"Hermite-Biehler domination iff zero statement; vacuous as stated","HermiteBiehler.lean correction"),
(35,'Probe','ThetaStar','C',"probe with every length free tops out at theta* ~ 0.875","full_lp.sage; GeneralRowNorm"),
(36,'Golden','Probe','N',"Q(zeta_5) gives theta gain 1/10, no amplification","FieldWall; FifthFrequency"),
(37,'Golden','Fricke','T',"golden Hecke block: eigenvalues -phi, 1/phi, Fricke-odd at 107, 167, 191","GoldenPhase; weight_aspect (3)"),
(38,'ThetaStar','DBN','T',"7/8 gives |Re rho - 1/2| <= 3/8, hence Lambda <= 9/128","DeBruijnLadder"),
(39,'LeeYang','DBN','P',"Lee-Yang, heat semigroup, symmetry: three sources of real-rootedness","thesis RHClose/SpectralDoor"),
(40,'Golden','Aeta','N',"quasicrystals have no stated link to Deuring window or Fricke dual","2026-10-24_quasicrystal_strand.md"),
(41,'MP','WindowForm','N',"Mellin-Parseval self-convolution is blind to off-line zeros","LIVE_PROOF §8, 2026-10-23"),
(42,'ArgPrinciple','LevelExpl','T',"argument principle: contour integral equals weighted zero sum (Mathlib only)","ArgumentPrinciple.lean"),
(43,'LevelExpl','ConductorForm','T',"zero sum: left edge is the conductor q/N0 = |D| (43a)","LevelExplicit.lean, LeftEdge.lean"),
(43,'LevelExpl','InvL','T',"zero sum: right edge is von Mangoldt series, Lambda_eta on window (43b)","LevelExplicit.lean"),
(44,'WindowForm','LevelExpl','T',"finite-height window form equals its zero sum; nonnegative on the line","LevelExplicit.lean"),
(45,'KappaOne','Cert','T',"kappa <= 1 of ghosted window form gives zeros on the line","PhotonLevelExplicit.lean; VisibleZeros.lean"),
(46,'DualRemainder','LevelExpl','T',"||R(w)|| < 1 makes Lambda_S nonzero on Re s <= Aleft","LeftEdge.lean"),
(47,'KappaOne','RH','T',"tower with KappaOne at every level gives RH (47a)","KappaRH.lean"),
(47,'PhotonTower','RH','T',"PreTower data is the other input to riemannHypothesis_of_kappaOne (47b)","KappaRH.lean"),
(48,'Walk','PencilPoly','T',"pencil zeros = walk eigenvalue a; on the line when a^2 < 4p","RH_Shot_heckePoly_eq_zero_iff, _zero_re_eq_half (sealed)"),
(49,'Photon','Walk','T',"photon a = p+1 outside the band: the exceptional real point","RH_Shot_photon_outside_band (sealed)"),
(50,'ArgPrinciple','ZetaXi','T',"argument principle on xi: zeta's zero sum on rectangles","RH_Shot_zeta_explicit_formula_rect (sealed)"),
(51,'ZetaXi','WeilRect','T',"pairing >= 0 for all polynomials <=> zeros on the line (Lagrange; converse)","RH_Shot_weil_rect, _weil_rect_converse, _hpos_iff_onLine (sealed)"),
(52,'WeilRect','RH','T',"Weil positivity on rectangles gives the leaf (hypothesis <=> conclusion)","RH_Shot_zeta_ne_zero_of_weil_positivity (sealed)"),
(53,'HSP','RH','T',"self-adjoint A >= 1/4 realising the zeros gives the leaf","RH_Shot_zeta_ne_zero_of_HSP (sealed)"),
(54,'Transport','HSP','T',"norm limits of self-adjoint A_n >= 1/4 stay so","RH_Shot_transport, _zeta_ne_zero_of_transport (sealed)"),
(55,'Walk','HSP','T',"one mechanism: real eigenvalue + band => the line","RH_WalkAngle_re_eq_half_of_real_of_lt; RH_Shot_re_eq_half_of_eigen_of_ge_quarter (sealed)"),
(56,'ZetaLowStrip','RH','T',"excludes real zeros in (1/2,1) unconditionally","RH_Shot_riemannZeta_re_neg_im_zero_of_real (sealed)"),
(57,'EulerDoor','RH','N',"door vacuous: its hypothesis is false (sum 1/p diverges; the pole)","not_eulerProduct_converges; closing_shot section 16"),
(58,'DeepRHchi','Leta0','T',"pole-free Deep RH => L(s,chi) != 0 on Re s > 1/2 (chi_-3, chi_5)","deeprh_doors section 1 (compiled, not yet frozen)"),
(59,'DeepRHzeta','RH','T',"pole-corrected Deep RH => the leaf; hypothesis <=> RH (<= classical)","deeprh_doors section 2 (compiled, not yet frozen)"),
(60,'Edge','ArchWeight','T',"edge K-Bessel carries Gamma(nu) in the degenerate limit","RH_Shot_besselKernel_tendsto_Gamma (sealed)"),
(61,'Hodge167','Golden','C',"W-odd part = golden kernel at 167, twisted form -12 I (cert); Hodge-index reading withdrawn (index grows)","Cert_hodge167; receipt 2026-10-29_hodge167"),
(62,'PhotonTower','SumWeil','N',"photon-row level forms do not converge to zeta_K's Weil form (log p term)","receipt 2026-10-29_photon_limit"),
(63,'Fricke','WindowForm','N',"no fixed-map (flow, heat, complex-time) realisation of the odd window form","receipt 2026-10-29_fricke_parity_v2"),
(64,'LevelZeros','DeepRHzeta','N',"finite-level Deep-RH convergence comes from finiteness; does not transfer","receipt 2026-10-30_deep_bridge"),
(65,'PencilPi1','WindowForm','C',"YMClosure Dirichlet-form identity transfers exactly to the level Weil operator (d-reversible, row sum r, off-diagonals >= 0)","receipt 2026-10-29_brandt_sos; ForMathlib BrandtShiftedPosDef"),
(66,'PencilPi1','PosRemainder','N',"the SOS certificate needs >= 99.5% of the true cusp gap; Cheeger gives 10-24%; never reaches the Deligne range","receipt 2026-10-29_brandt_sos"),
(67,'Golden','LevelDet','C',"golden lattice at 23,67,107,167,191,199: every T_l (l <= 47) is multiplication by a_l in Z[phi]; -T_2 ~ [[1,1],[1,0]]","receipt 2026-10-29_phi_spiral (Part 1)"),
(68,'Golden','Fricke','N',"root number eps (-1 at 107,167,191) not separated by residue, unit norm or field","receipt 2026-10-29_phi_spiral (Parts 2-3)"),
(69,'Golden','WindowForm','C',"golden Weil element totally positive at every level (X <= 100), a sum of 3 squares in Z[phi]; near the cone boundary at 23,67,199","receipt 2026-10-29_golden_cone"),
(70,'WindowForm','KappaOne','N',"no flow in X: Q^(X) is a step function (contour shift); no entropy or maximum principle","receipt 2026-10-29_flow_entropy"),
(71,'Unit10','PencilPoly','T',"Frobenius companion satisfies the pencil; Tr F^k = Dickson power sums; Newton identity = log-derivative of the Euler factor","RH_Thesis_FrobeniusTrace_* (sealed, unit 10)"),
(72,'Unit10','Pole','T',"Hecke operator's photon eigenvalue = (1-N^-s)(1-N^1-s) zeta(s) zeta(s-1), Re s > 2","RH_Thesis_HeckeLOperator_heckeL_photon_zeta (sealed, unit 10)"),
(73,'Unit10','HSP','C',"height Gram <T_m v, T_n v> >= 0, one square on eigenlines (Rosati/Neron-Tate shape); finite level only","RH_Thesis_DeBruijnBudget_heightGram_* (sealed, unit 10)"),
(74,'SharpGap','RH','T',"strict Polya gap on every window gives RH (octant close); the gap <=> RH","thesis OctantClose, sharpGap_iff_rh (intake, trio)"),
(75,'WeilRect','SharpGap','C',"the same Weil positivity in Polya coordinates: weilForm(Phi f) = E - Var/8","thesis weilForm_eq_energy_sub_variance (intake)"),
(76,'BandBase','WeilRect','P',"unconditional Weil positivity up to x = 2.99 needs hM (10-digit certificate); hdelta, hS proved","plan 2026-10-30_band_base; receipt 2026-10-30_band_sweep (MIXED)"),
(77,'LowRung','WeilRect','P',"prime-free rung: hM margin 0.06 at x0 = 1.5 (Lean-sized), 1e-3 at 1.99; not on the leaf's path","receipt 2026-10-30_rung_x2 (POS)"),
(78,'BandBase','GroundState','C',"the pencil's near-null vector (lambda_min 2.5e-8 at 2.99) has Fourier zeros at the zeta zeros (Connes-Consani-Moscovici)","receipt 2026-10-30_ground_state (POS)"),
(79,'GroundState','HSP','P',"window forms = positive operator family whose ground states locate the zeros; RH <=> lambda_min(x) >= 0 for all x","LIVE_PROOF 0.0 (2026-10-30)"),
]
OPEN = ('DualRemainder','PosRemainder')
sty = {'X':('#2b6cb0','dashed','1.6'),'T':('black','solid','1.6'),'C':('gray55','solid','1.6'),'P':('black','dashed','1.4'),
       'N':('red','dotted','2.0'),'S':('darkorange','dashed','2.2')}
def esc(s): return s.replace('"','\\"').replace('\n','\\n')
L=[]
L.append('digraph G {')
L.append('graph [rankdir=LR, fontname="Helvetica", fontsize=12, nodesep=0.35, ranksep=1.0, splines=true, overlap=false, label="The connections between the pieces of the Riemann-hypothesis work (LIVE_PROOF.md 7.14, with the 2026-10-25 entries): typed by what kind of connection each is", labelloc=t, labeljust=l, fontsize=18, newrank=true];')
L.append('node [shape=box, style="filled,rounded", fillcolor="white", fontname="Helvetica", fontsize=11, margin="0.12,0.07", penwidth=1.2];')
L.append('edge [fontname="Helvetica", fontsize=11, arrowsize=0.8];')
CL = {
 'forward route to L(eta)': ['RowS','Aeta','Fk','LevelZeros','Leta','InvL','RenormLevel','ZeroCount','CollidedPairs','Jensen'],
 'the dual side (Fricke, conductor)': ['DualSide','Fricke','Poisson','CharEta2','ConductorForm','ScatChannel'],
 'the level explicit formula (unit 3)': ['ArgPrinciple','LevelExpl','DualRemainder','PosRemainder','GrossSum'],
 'the kappa instrument (Weil form, pole, pencil)': ['WindowForm','Pole','Photon','PencilPi1','CombTrunc','MP','SumWeil'],
 'the RH end: restatements and the tower': ['KappaEvery','KappaOne','Cert','HB','PhotonTower','RH'],
 'photon target (OpenAI) and the pencil polynomial': ['PhotonTarget','Leta0','PencilPoly','LevelDet','EichlerSelberg','LeeYang'],
 'archimedean side': ['ArchWeight','RS','Throat','HeatMellin'],
 'probe, golden, de Bruijn-Newman': ['Golden','Probe','ThetaStar','DBN'],
 'zeta itself: Weil, HSP, Deep RH (2026-10-29/30)': ['ZetaXi','WeilRect','HSP','Transport','Walk','EulerDoor','DeepRHchi','DeepRHzeta','Edge','ZetaLowStrip','Hodge167','Unit10','BandBase','LowRung','SharpGap','GroundState'],
 'to explore (proposed 2026-10-26, LIVE_PROOF 0.4; nothing here is tested or written yet)': ['Front','WardId','GrossW','Krein7','JointLimit','Six'],
}
inCl={k for v in CL.values() for k in v}
assert inCl==set(N), (set(N)-inCl, inCl-set(N))
def nodeline(k):
    lab,f=N[k]
    a=[f'label="{esc(lab)}"']
    if f=='R': a.append('shape=box, style="striped", fillcolor="gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95", penwidth=1.6')
    if f=='G': a.append('color="#1a9850", penwidth=4.0')
    if f=='g': a.append('color="#1a9850", penwidth=4.0, style="filled,rounded,dashed"')
    if f=='O': a.append('color="red", penwidth=4.0, fillcolor="#ffe5e5"')
    return f'"{k}" [{", ".join(a)}];'
for i,(cn,ks) in enumerate(CL.items()):
    L.append(f'subgraph cluster_{i} {{ label="{cn}"; fontsize=14; fontcolor="gray30"; color="gray70"; style="rounded"; margin=14;')
    for k in ks: L.append(nodeline(k))
    L.append('}')
for k,(lab,f) in []:
    a=[f'label="{esc(lab)}"']
    if f=='R': a.append('shape=box, style="striped", fillcolor="gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95:gray84:gray95", penwidth=1.6')
    if f=='G': a.append('color="#1a9850", penwidth=4.0')
    if f=='g': a.append('color="#1a9850", penwidth=4.0, style="filled,rounded,dashed"')
    if f=='O': a.append('color="red", penwidth=4.0, fillcolor="#ffe5e5"')
    L.append(f'"{k}" [{", ".join(a)}];')
for n,a,b,t,txt,wh in R:
    c,s,w = sty[t]
    lab = str(n)
    suffix = ''
    if n in (28,32,43,47):
        # letter
        suffix = txt[txt.rfind('(')+1:-1] if txt.endswith(')') else ''
        lab = suffix if suffix else str(n)
    L.append(f'"{a}" -> "{b}" [color="{c}", style={s}, penwidth={w}, fontcolor="{c if c!="gray55" else "gray35"}", label=" {lab} ", tooltip="{esc(txt)}"];')
a,b = OPEN
L.append('"PosRemainder" -> "WindowForm" [style=invis];')
L.append(f'"{a}" -> "{b}" [color="red", penwidth=7, arrowsize=1.4, fontcolor="red", fontsize=13, label="6 => (OPEN)\\nOPEN: refuted in the dual-remainder form\\nat p = 5003 (receipt 2026-10-25);\\nstrip-restricted form = the pinning\\n(restatement)"];')
# legend
leg = '''<<TABLE BORDER="1" CELLBORDER="0" CELLSPACING="2" CELLPADDING="3" BGCOLOR="white">
<TR><TD ALIGN="LEFT"><B>Legend</B> (edge label = row of the 7.14 table)</TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="black">T  solid black: proved in Lean, standard axioms</FONT></TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="gray35">C  solid grey: Sage/Python measurement with receipt</FONT></TD></TR>
<TR><TD ALIGN="LEFT">P  dashed black: derivation / prose only</TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="red">N  dotted red: tested negative (no such link)</FONT></TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="darkorange">S  dashed orange: Lean with a sorry</FONT></TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="red"><B>thick red: the one connection not established</B></FONT></TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="#2b6cb0"><B>X  blue dashed: proposed connection to explore (2026-10-26, LIVE_PROOF 0.4), not yet tested or written</B></FONT></TD></TR>
<TR><TD ALIGN="LEFT">grey hatched node: RH-equivalent in disguise ("restatement")</TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="#1a9850"><B>thick green border</B></FONT>: sealed in this repository (0.1)</TD></TR>
<TR><TD ALIGN="LEFT"><FONT COLOR="#1a9850"><B>thick green dashed border</B></FONT>: pieces sealed, whole not</TD></TR>
<TR><TD ALIGN="LEFT">28a/28b, 32a/32b, 43a/43b, 47a/47b: one row, two edges</TD></TR>
<TR><TD ALIGN="LEFT"><B>2026-10-25 receipts</B></TD></TR>
<TR><TD ALIGN="LEFT">dh_control (TEST, positive): kappa of the window form (node "window form")<BR ALIGN="LEFT"/>sees off-line zeros inside its span's reach; DH zeros at 85.7, 114.2<BR ALIGN="LEFT"/>are out of reach of the standard spans (no information).<BR ALIGN="LEFT"/></TD></TR>
<TR><TD ALIGN="LEFT">dual_remainder (NEG): at p = 5003 the level's own window form is<BR ALIGN="LEFT"/>indefinite (kappa 2-3); far-left zeros of Lambda_S are the cause.<BR ALIGN="LEFT"/></TD></TR>
<TR><TD ALIGN="LEFT">KappaOne iff visible zeros on the line and simple (assessment 1):<BR ALIGN="LEFT"/>row 47's input is a restatement.<BR ALIGN="LEFT"/></TD></TR>
</TABLE>>'''
L.append(f'Legend [shape=plain, label={leg}];')
L.append('{rank=sink; Legend}')
L.append('}')
open('dag/graphs/connections.dot','w').write('\n'.join(L))

# markdown
cnt=collections.Counter(t for *_,t,_,_ in [(r[0],r[1],r[2],r[3],r[4],r[5]) for r in R])

names = {k:v[0].split('\n')[0] for k,v in N.items()}
order=['T','C','P','N','S']
ec=collections.Counter(r[3] for r in R)
rc=collections.Counter()
seen=set()
for r in R:
    if r[0] not in seen: seen.add(r[0]); rc[r[3]]+=1
nm = {'T':'T proved in Lean','C':'C Sage measurement, receipt','P':'P derivation / prose','N':'N tested negative','S':'S Lean with a sorry'}
md=['# The connections between the pieces (LIVE_PROOF.md 7.14)','',
'Picture: `connections.svg` (and `connections.png`, dpi 60), source `connections.dot`. Source of truth: LIVE_PROOF.md 7.14 (47 rows), its closing paragraph, the two 2026-10-25 entries at the end of section 8, `dag/plans/2026-10-25_kappa_to_rh_assessment.md` section 1, and section 0.1 for what is sealed.','',
'Where a row lists several statuses, the type shown is the one the drawn edge carries: T if the Lean part is the relation itself, S if a sorry is part of it, N if the relation is stated negatively. Rows 28, 32, 43, 47 are drawn as two edges (a, b). The thick red edge is the one connection not established and is not a row of the table.','',
'| row | from | to | type | what it says | where |','|---|---|---|---|---|---|']
cnt={}
for n,a,b,t,txt,wh in R:
    cnt[n]=cnt.get(n,0)+1
    l=str(n)
    if n in (28,32,43,47):
        l=f"{n}{'ab'[cnt[n]-1]}"
        txt=txt[:txt.rfind('(')].strip()
    md.append(f'| {l} | {names[a]} | {names[b]} | {t} | {txt} | {wh} |')
md.append("| 6 (open) | the level's dual remainder 1 + R(2-s) | remainder positive on every window, uniform in p (archimedean transfer W1) | OPEN | the connection not established; refuted in dual-remainder form at p = 5003 | LIVE_PROOF.md 7.14 closing paragraph; section 8, 2026-10-25 dual_remainder; compute/receipts/2026-10-25_dual_remainder |")
md+=['','## Count of edges by type','','| type | edges | rows (by the type drawn) |','|---|---|---|']
for t in order: md.append(f'| {nm[t]} | {ec[t]} | {rc[t]} |')
md.append('| OPEN (thick red, not a table row) | 1 | 0 |')
md.append(f'| total | {sum(ec.values())+1} | {sum(rc.values())} |')
md+=['',f'The 47 table rows draw as {len(R)} edges (rows 28, 32, 43, 47 are each two edges) plus the one open edge.','',
'## Nodes marked as restatements (RH-equivalent in disguise)','',
'- kappa = 1 on every window (row 19: Weil criterion in Pontryagin form).',
"- KappaOne at every level (row 47; assessment section 1: KappaOne holds iff the visible zeros are on the line and simple, so row 47's input restates the conclusion).",
'- Hermite-Biehler domination below Re s = 1 (row 34: iff the zero statement; vacuous as stated).',
"- The symmetric photon tower's existence fields (the PreTower / symmetricLevelTower_exists input to rows 4 and 47).",
"- Noted on the open edge: the strip-restricted form of the dual remainder is the pinning of the level's strip zeros to L(eta)'s zeros, a restatement.",'',
'## Nodes with a green border (sealed in this repository, LIVE_PROOF.md 0.1; 156 of 158 statements sealed)','',
'- Solid green: forward level F_k (strip_tendsto); zeros of the levels (Hurwitz local form, brandt_rows_zeroFree_iff); pencil Pi_1 space (Brandt positivity: at most one negative eigenvalue for pencil, orbit and kernel Gram matrices); argument principle on a rectangle; conductor form (F_eq_conductor_form, the dual conductor).',
"- Dashed green (pieces sealed, whole not): the level's explicit formula (argument principle, left edge, Lambda facts sealed; the zero-sum identity belongs to waves 2 and 3, bundles LevelArith, ZerosIn, Aleft, LevelInv, not sealed as of 0.1); 1/L(eta) (the von Mangoldt pair); the dual remainder (Lambda_S nonzero left of Aleft); RH (the reduction to zeta != 0 on Re s > 1/2 is sealed, that leaf is the only sorry).",'',
'## Receipts of 2026-10-25 carried on the picture','',
"- dh_control (TEST, positive): the window form's kappa reports off-line zeros exactly when the span's frequency reach resolves them (Epstein c = 1/2: kappa 2); Davenport-Heilbronn's pairs at 85.7 and 114.2 are beyond the standard spans, so kappa = 0 there is no information. Bears on rows 18-20.",
"- dual_remainder (NEG): at p = 5003 the level's own window form is indefinite (kappa 2-3, lambda_min -1.5e13), because of far-left zeros of Lambda_S; the dual-remainder form of the open edge is refuted as a statement uniform in p.",'',
"## The graph's one missing edge",'',
"The edge from the level's dual remainder to a remainder that is positive on every window, uniformly in p (row 6's \"=>\", the archimedean transfer W1), is the only connection the table calls not established, and it is the one that would turn the measured, per-level, finite statements into a statement about L(eta) and zeta. Its dual-remainder form was refuted at p = 5003 on 2026-10-25, because the far-left zeros of the finite level make the full window form indefinite, so what survives is the strip-restricted form. That form says the level's strip zeros sit on L(eta)'s zeros, which is the pinning of rows 14, 15 and 45 to 47, a restatement of KappaOne, so the missing edge is not an unproved lemma beside proved ones but an edge whose only surviving form is the conclusion.",'']
open('dag/graphs/connections.md','w').write('\n'.join(md))
print(ec,rc,len(R))
