Colloquium: Quantum and Classical Discrete Time Crystals
Michael P. Zaletel
Department of Physics,
University of California, Berkeley,
California 94720 USA
Materials Science Division,
Lawrence Berkeley National Laboratory, Berkeley,
California 94720 USA
Mikhail Lukin
Department of Physics,
Haarvard University, Cambridge,
MA 02138 USA
Christopher Monroe
Duke Quantum Center,
Department of Electrical and Computer Engineering,
Department of Physics,
Duke University,
Durham NC 27701 USA
Chetan Nayak
Microsoft Quantum, Station Q,
University of California, Santa Barbara,
CA 93106 USA
Department of Physics,
University of California, Santa Barbara,
CA 93106 USA
Frank Wilczek
Center for Theoretical Physics, MIT,
Cambridge MA 02139 USA;
T. D. Lee Institute and Wilczek Quantum Center,
SJTU, Shanghai;
Arizona State University,
Tempe AZ USA;
Stockholm University
Stockholm, Sweden
Norman Y. Yao
Department of Physics,
University of California, Berkeley,
California 94720 USA
(Dated: May 17, 2023)
The spontaneous breaking of time translation symmetry has led to the discovery of a
new phase of matter – the discrete time crystal. Discrete time crystals exhibit rigid
subharmonic oscillations, which result from a combination of many-body interactions,
collective synchronization, and ergodicity breaking. This Colloquium reviews recent
theoretical and experimental advances in the study of quantum and classical discrete
time crystals. We focus on the breaking of ergodicity as the key to discrete time crystals
and the delaying of ergodicity as the source of numerous phenomena that share many
of the properties of discrete time crystals, including the AC Josephson effect, coupled
map lattices, and Faraday waves. Theoretically, there exists a diverse array of strategies to stabilize time crystalline order in both closed and open systems, ranging from
localization and prethermalization to dissipation and error correction. Experimentally,
many-body quantum simulators provide a natural platform for investigating signatures
of time crystalline order; recent work utilizing trapped ions, solid-state spin systems,
and superconducting qubits will be reviewed. Finally, this Colloquium concludes by
describing outstanding challenges in the field and a vision for new directions on both
the experimental and theoretical fronts.
arXiv:2305.08904v1 [quant-ph] 15 May 2023
2
CONTENTS
I. Introduction: Spontaneous Breaking of Time Translation
Symmetry 2
II. What defines a time-crystalline phase of matter? 4
A. Illustrative examples 5
III. Floquet Hamiltonian systems 7
A. Faraday waves 7
B. Floquet Hamiltonians and emergent symmetries 7
1. The rotating frame: constructing the Floquet
Hamiltonian 8
2. Time translation symmetry breaking as internal
symmetry breaking of the Floquet Hamiltonian 9
3. The spectral perspective 9
4. Application to many-body parametric resonance 10
C. Ergodicity, destroyer of time-crystals 11
IV. Closed, periodically-driven quantum systems 11
A. Introduction to quantum Floquet phases 11
B. Many-body localized discrete time crystal 13
C. Experimental signatures of disordered time crystals 13
1. Trapped ion spin chains 13
2. Spins in condensed matter 14
3. Superconducting transmon qubits 14
D. Prethermal discrete time crystal 15
1. Floquet prethermalization 15
2. Prethermal discrete time crystal in a 1D trapped
ion chain 16
E. Periodically driven Bose-Einstein Condensates 17
V. Open, periodically-driven systems and stochastic
dynamics 19
A. “Activated” time-crystals 20
B. Experimental realizations of activated time-crystals:
pendula, AC-driven charge density waves, and
fractional Shapiro steps 21
C. Ergodicity in open systems 23
D. Probabilistic cellular automata 24
E. An absolutely stable open time-crystal: the π-Toom
model 24
F. Open Hamiltonian and quantum dynamics 26
VI. Outlook and future directions 26
A. New venues for time crystals 26
1. Quantum many-body scars 26
2. Stark time crystals 26
B. Prethermalization beyond Floquet quantum systems 27
1. Classical prethermal discrete time crystals 27
2. Higher-M discrete time crystals 27
3. Prethermal time quasi-crystals 27
C. Applications: from metrology to quantum information
benchmarking 28
D. Concluding Remarks 29
References 29
I. INTRODUCTION: SPONTANEOUS BREAKING OF
TIME TRANSLATION SYMMETRY
Spontaneous symmetry breaking is a remarkable collective phenomenon: an assembly of constituents, each
interacting with only its nearby neighbors, manages to
align its behavior across large spatial and temporal separations. The concept has wide-ranging applications, from
crystalline and magnetic ordering to superfluidity, superconductivity, and the generation of particle masses.
Recently there has been a burst of activity surrounding the spontaneous breaking of symmetries that involve
time translation (Else et al., 2016; Khemani et al., 2016;
Sacha, 2015; Shapere and Wilczek, 2012b; Wilczek, 2012;
Yao et al., 2017). These explorations have exposed new
phenomena and new opportunities, but also important
subtleties. In this Colloquium, we will discuss both the
resulting sharpening of theoretical concepts and the discovery of previously unsuspected new phases of matter.
We will also discuss open questions and potential applications.
Landau-Ginzburg theory is the starting point for many
theoretical treatments of spontaneous symmetry breaking. In a simple but representative example of this framework, one considers the theory of a complex scalar field
φ(x, t) whose equations are invariant under a phase transformation φ → e
iλφ. Physically, φ might represent the
field associated with the creation and annihilation of
bosonic particles (e.g., 4He atoms), s-wave spin singlet
Cooper pairs, or the distribution of a planar spin density. Within the Landau-Ginzburg paradigm, a key role is
played by the energy (or more generally the free energy)
of a field configuration. The simplest energy functional
consistent with symmetries is given by:
V (φ) = b4|∇φ|
4 + b2|∇φ|
2 + a2|φ|
2 + a4|φ|
4 = H = −L,
(1)
where {a2, a4, b2, b4} are real-valued parameters while
H, L denote the Hamiltonian and Lagrangian densities,
respectively. Taking a4, b4 > 0 insures stability against
rapid spatial variations and large fields.
If a2 < 0, states with hφi 6= 0 are energetically favorable, spontaneously breaking the phase rotation symmetry. If b2 < 0, states with h∇φi 6= 0 are favorable,
spontaneously breaking the spatial translation symmetry and indicating the emergence of spatial patterns. By
reducing the symmetry, the system gains a non-zero energy per unit volume. In the limit of infinite volume, the
symmetry of all physically realizable states is less than
the symmetry of the original equations. This is the mechanism of spontaneous symmetry breaking in equilibrium.
Physicists are accustomed, in many contexts, to treating time and space on an equal footing. Thus, one could
imagine generalizing Eq. (1) to include time derivatives.
In a Lagrangian framework, it is natural to consider
adding the leading order kinetic terms,
Lkin. = c4|∂tφ|
4 + c2|∂tφ|
2
, (2)
which corresponds to the energy density Hkin. =
3c4|∂tφ|
4 +c2|∂tφ|
2
. For c2 < 0, c4 > 0, it is energetically
favorable to have h∂tφi 6= 0, implying the spontaneous
breaking of time translation symmetry.
3
This line of reasoning suggests that spontaneous timetranslation symmetry-breaking (SτB) is straightforward
to achieve. But subtleties abound (Shapere and Wilczek,
2012b; Wilczek, 2012). Quantum mechanics requires
Hamiltonians, and for non-singular Hamiltonians, Hamilton’s equations, ∂tφ = ∂pH, ∂tp = −∂φH, imply that
a system is stationary at any energy minima. Thus a
ground state cannot exhibit periodic oscillations. The
behavior of Eq. (2) is able to evade this this conclusion
because ∂tφ is not a single-valued function of the canonical momentum [i.e., p(∂tφ) = δLkin.
δ∂tφ
does not have a
unique inverse ∂tφ(p)], and consequently, neither is the
Hamiltonian.(Shapere and Wilczek, 2012b) This is not
necessarily an insurmountable problem. Indeed for such
singular Hamiltonians it is often possible to construct
consistent (in particular, unitary) quantum theories that
realize the corresponding classical dynamics in the limit
of large quantum numbers (Chi and He, 2014; Choudhury
and Guha, 2019; Shapere and Wilczek, 2012a,b; Zhao
et al., 2013). Moreover, singular Hamiltonians that support time-dependent minima can arise as limiting cases
of non-singular Hamiltonians as appropriate parameters
are taken large. A limiting theory can be valuable, because it is often more tractable than the full theory, while
being accurate within a large range of parameter space
(Alekseev et al., 2020; Dai et al., 2020, 2019; Shapere
and Wilczek, 2019). However, away from this limit several authors (Bruno, 2013; Nozi`eres, 2013; Watanabe and
Oshikawa, 2015) have argued that persistent oscillations
cannot arise in a quantum system that is in equilibrium
with respect to a local Hamiltonian.
These subtleties suggest that the application of the
Landau paradigm to SτB may not be as easy as Eq. (2)
would lead us to believe. An additional necessary ingredient for SτB is a robust mechanism for ergodicity breaking
which enables the dynamics of the system to “remember”
the initial condition (e.g. the complex phase of φ) out to
infinite times. Spontaneous symmetry breaking is a special case of ergodicity breaking. Focusing on this aspect
of spontaneous symmetry breaking leads to the following
formulations of SτB: it is a form of ergodicity breaking
in which a generic ensemble of initial conditions exhibits
persistent oscillations with a temporal phase shift that
remembers the initial condition (cf. (3)).
In recent years, a non-equilibrium route to SτB has
been discovered in the context of Hamiltonians periodically driven at frequency ωD. Such “Floquet” systems (Floquet, 1883) feature a reduced, discrete timetranslation symmetry H(t + 2π/ωD) = H(t), where
T0 = 2π/ωD is the driving period. When a simple harmonic oscillator is driven at frequency ωD, it responds at
frequency ωD, regardless of its natural frequency. This is
even true of many non-linear systems that are far more
complex: when driven at frequency ωD, their observable
properties respond at integer harmonics of ωD, regardless
of their detailed structure. In this case, the observable
behavior evolves with the same discrete time-translation
symmetry as the underlying equations of motion. In contrast, a system is said to exhibit a subharmonic response
if there are properties which oscillate at frequency ωD/m
for some integer m > 1. Such a subharmonic response
spontaneously breaks the discrete time-translation symmetry down to the smaller subgroup t → t + 2πn/ωD
with n ∈ mZ. If this SτB is stable to perturbations, the
system is a “discrete time crystal” (Else et al., 2020b;
Guo and Liang, 2020; Khemani et al., 2019; Sacha, 2020;
Sacha and Zakrzewski, 2017). Owing to the periodic
drive, it is not obvious how to stabilize such behavior.
Within the Landau paradigm, spontaneous symmetrybreaking phases retain their order in the face of fluctuations (both thermal and quantum) by virtue of the energy
penalty associated with misaligned regions. But this is
not possible for a discrete time crystal, since energy is
not conserved in a driven system. The oscillations in distant parts of the system must remain in lockstep even
though the energy penalty for failing to do so can easily
be over-ridden by the energy supplied by the drive.
The aim of this Colloquium is to give a unifying perspective on various non-equilibrium mechanisms for discrete SτB in closed (Fig. 1) and open (Fig. 2) systems.
By centering our discussion in the language of dynamical systems, we hope to highlight the connections — and
contrasts — between the rich literature on subharmonic
responses in dynamical systems and more recent developments in the context of closed quantum systems. Until
recently, many-body systems exhibiting SτB, such as period doubling in coupled map lattices, were only found
in open systems that relied fundamentally on dissipation.
They could be viewed as a type of engine: the energy
supplied by the frequency-ωD drive is converted to frequency ωD/m motion while releasing heat to a cold bath.
With the discovery of many-body localized (MBL) discrete time crystals, a qualitatively different form of SτB
was discovered: one that does not generate any entropy
at all.
In an MBL time crystal, the time scale of SτB oscillations diverges exponentially as the system size alone is
increased. However, for practical purposes it is also of
interest to know if there are other physical parameters
whose limiting behavior can drive such an exponential
increase, for example, the drive frequency ωD → ∞; the
temperature T → 0; or the particle density n → ∞.
This will lead us to the notion of prethermal, activated,
and driven-BEC time crystals, respectively. A key tool
which is common to both of these “exponentially good”
time-crystals and to their MBL counterpart is the emergence of an effective time-independent Floquet Hamiltonian, Heff, which governs the dynamics out to exponentially long time scales. Crucially, Heff can exhibit emergent symmetries that are protected by the underlying
time-translation symmetry of the drive. In a pleasing return to form, SτB can then be understood in terms of the
4
Floquet Prethermalization
Large driving frequency à energy absorption
from the drive is exponentially suppressed
During the intermediate prethermal regime,
time-crystalline order can persist for
Many-body Localization
Disorder à breaking of ergodicity and
prevention of energy absorption from drive
Few-body Systems
KAM Theorem à stability of subharmonic
response / time translation symmetry breaking
E.g. parametric resonance of a single non-linear
oscillator, Arnold tongues, etc.
Closed / Deterministic Systems
Classical Systems
⌧ ⇠ e!/J
Quantum Systems
N. Y. Yao,A. C. Potter,I.-D. Potirniche,and A. Vishwanath1
Department of Physics, University of California Berkeley, Berkeley, California 94720, USA
2
Department of Physics, University of Texas at Austin, Austin, Texas 78712, USA
3
Department of Physics, Harvard University, Cambridge, Massachusetts 02138, USA
(Received 5 November 2016; published 18 January 2017; publisher error corrected 19 January 2017)
Despite being forbidden in equilibrium, spontaneous breaking of time translation symmetry can occur in
periodically driven, Floquet systems with discrete time-translation symmetry. The period of the resulting
discrete time crystal is quantized to an integer multiple of the drive period, arising from a combination of
collective synchronization and many body localization. Here, we consider a simple model for a onedimensional discrete time crystal which explicitly reveals the rigidity of the emergent oscillations as the drive
is varied. We numerically map out its phase diagram and compute the properties of the dynamical phase
transition where the time crystal melts into a trivial Floquet insulator. Moreover, we demonstrate that
the model can be realized with current experimental technologies and propose a blueprint based upon a one
dimensional chain of trapped ions. Using experimental parameters (featuring long-range interactions), we
identify the phase boundaries of the ion-time-crystal and propose a measurable signature of the symmetry
breaking phase transition.
DOI: 10.1103/PhysRevLett.118.030401
Spontaneous symmetry breaking—where a quantum state
breaks an underlying symmetry of its parent Hamiltonian—
represents a unifying concept in modern physics [1,2].
Its ubiquity spans from condensed matter and atomic
physics to high energy particle physics; indeed, examples
of the phenomenon abound in nature: superconductors,
Bose-Einstein condensates, (anti)ferromagnets, any crystal,
and Higgs mass generation for fundamental particles. This
diversity seems to suggest that almost any symmetry can be
broken.
Spurred by this notion, and the analogy to spatial crystals,
Wilczek proposed the intriguing concept of a “time crystal”—
a state which spontaneously breaks continuous time translation symmetry [3–5]. Subsequent work developed more
precise definitions of suchtimetranslation symmetry breaking
(TTSB) [6–8] and ultimately, led to a proof of the “absence of
(equilibrium) quantum time crystals” [9]. However, this proof
leaves the door open to TTSB in an intrinsically out-ofequilibrium setting, and recent work[10,11]has demonstrated
that quantum systems subject to periodic driving can indeed
exhibit discrete TTSB [10–13]; such systems develop persistent macroscopic oscillations at an integer multiple of the
driving period, manifesting in a subharmonic response for
physical observables.
An important constraint on symmetry breaking in manybody Floquet systems is the need for disorder and localization [10–17]. In the translation-invariant setting, Floquet
eigenstates are short-range correlated and resemble infinite
temperature states which cannot exhibit symmetry breaking
[15,18,19]. Under certain conditions, however, prethermal
time-crystal-like dynamics can persist for long times [20,21]
even in the absence of localization before ultimately being
destroyed by thermalization [17,22].
In this Letter, we present three main results. First, by
exploring the interplay between entanglement, many body
localization and TTSB, we produce a phase diagram for a
discrete time crystal (DTC) [24]. The DTC, like other
FIG. 1. (a) Phase diagram of the discrete time crystal as a function
of interaction strength Jz and pulse imperfections ϵ. (b) Depicts the
location of the subharmonic Fourier peak as a function of ϵ. In
the noninteracting case (Jz ¼ 0), the peak tracks ϵ, while in the
interacting case (Jz ¼ 0.15), the peak remains rigidly locked
at ω=2. The pink region indicates the FWHM of the base of the
ω=2 peak. Data are obtained at L ¼ 14 with 102 disorder averages.
(c)–(d) Representative realizations of the subharmonic Fourier
response corresponding to ϵ in (b). All Fourier transforms are
computed using 10 <n< 150 Floquet periods.
0031-9007=17=118(3)=030401(6) 030401-1 © 2017 American Physical Society
Time crystalline order survives to ⌧ ! 1
Classical Hamiltonian Classical/Quantum Hamiltonian Quantum Hamiltonian
exhibits robust period-doubling behavior up
until the frequency-controlled heating time
scale, t* (Fig. 3B). In comparison, for the latter, all signatures of period doubling disappear
by the frequency-independent time scale tpre
(Fig. 3A). By investigating the lifetime of the
time-crystalline order as a function of the
energy density of the initial state, we identify
the phase boundary for the PDTC.
Our system consists of a one-dimensional
chain of 25 171Yb+ ions. Each ion encodes an effective spin-1/2 degree of freedom in its hyperfine levels j i F ¼ 0; mF ¼ 0 and jF ¼ 1; mF ¼
0i (Fig. 1A). Long-range Ising interactions
are generated through a pair of Raman laser
beams (33, 34). Arbitrary effective magnetic
fields can be applied either locally or globally
and single-site readout can be performed
simultaneously across the full chain (35),
enabling the direct measurement of the
Floquet dynamics of both the magnetization and the energy density.
The Floquet drive alternates between two
types of Hamiltonian dynamics (Fig. 1B): (i)
a global p-pulse around the ŷ axis and (ii) an
evolution for time T under a disorder-free,
long-range, mixed-field Ising model. This is
described by the two evolution operators
U1 ¼ exp "i
p
2
XN
i
sy
i
" #
U2 ¼ exp "iT XN
i<j
Jijsx
i sx
j þ By
XN
i¼1
sy
i þ Bz
XN
i¼1
sz
i
" # !
ð1Þ
where sv
i is the v-th component of the spin-1/2
Pauli operator for the i-th ion, and we adopt
the convention ℏ ¼ 1. Here, Jij > 0 is the longrange coupling with average nearest-neighbor
interaction strength J0 = 2p · 0.33 kHz, whereas
By = 2p ·0.5 kHzand Bz = 2p ·0.2kHzare global
effective magnetic fields. The Floquet unitary
UF = U2U1 implements the dynamics over a
period of the drive and has frequency w = 2p/T.
Within the prethermal window in time tpre <
t < t*, the stroboscopic dynamics of the system (every other period) are well approximated
by an effective prethermal Hamiltonian, which
to lowest order in 1/w is given by (30)
Heff ¼ XN
i<j
Jijsx
i sx
j þ By
XN
i¼1
sy
i ð2Þ
Kyprianidis et al., Science 372, 1192–1196 (2021) 11 June 2021 2 of 5
Fig. 1. Experimental setup and protocol. (A) Schematic of the 25-ion chain
(35). Single-site addressing (top), global Raman beams (middle), and statedependent fluorescence (bottom) enable the preparation, evolution, and
detection of the quantum dynamics. (B) For intermediate times (tpre < t < t*),
the system approaches an equilibrium state of the prethermal Hamiltonian Heff.
In the trivial Floquet phase, the magnetization after tpre decays to zero. In the
PDTC phase, the magnetization changes sign every period, which leads to a
robust subharmonic response. At times t ≫ t&
, Floquet heating brings the manybody system to a featureless infinite temperature ensemble. (C) (Top) Phase
diagram of Heff. Owing to the antiferromagnetic nature of the Ising interactions
Jij > 0, the ferromagnetic phase occurs at the top of the many-body spectrum.
(Bottom) Schematic of the stroboscopic magnetization dynamics in the trivial
(red) and PDTC (blue) phase (full and dashed curves represent even and odd
driving periods, respectively). When the energy density of the initial state is
above the critical value ec, the system is in the PDTC phase, and its lifetime
follows the frequency-dependent heating time t*.
RESEARCH | REPORT
on July 23, 2021 http://science.sciencemag.org/ Downloaded from
tr log(t) t⇤
hz
i i
FIG. 1 Schematic depicting strategies for stabilizing time crystalline order in periodically-driven, closed systems evolving via
deterministic dynamics. In few-body classical systems, such as a parametrically driven non-linear oscillator, stable subharmonic
responses are ubiquitous. This stability can be understood as a time-dependent extension of the Kolmogorov-Arnold-Moser
(KAM) theorem (Givental et al., 2009; Kolmogorov, 1954; M¨oser, 1962), which proves that quasiperiodic orbits of dynamical
systems remain robust to small perturbations (Sec. III.B.4). There is no quantum analog to this classical few-body strategy.
For many-body systems, both classical and quantum dynamics can exhibit Floquet prethermalization in the limit of large
driving frequencies (Sec. IV.D). During an intermediate prethermal window of time (i.e. before Floquet heating occurs), the
system can exhibit discrete time crystalline order. The lifetime of this order scales exponentially with the frequency of the
drive, τ ∼ e
ωD/J . In strongly disordered, quantum many-body systems, a phenomenon known as many-body localization
can occur. This prevents Floquet heating (see Sec. III.C) and also provides a mechanism for the many-body system to avoid
becoming ergodic. By breaking ergodicity, time crystalline order can persist to infinite times in the thermodynamic limit. Since
many-body localization relies upon the discreteness of quantum mechanical levels, there is no classical analog to this strategy.
breaking of these emergent symmetries and as an application of the Landau paradigm not to H(t), but rather
to Heff.
In the setting of Floquet dynamics, the environment
couples to the system only via a coherent drive. But
in any physical experiment, the environment itself is a
many-body system, and thus, coupling to it inevitably
comes along with dissipation and noise. Indeed, all experiments on discrete time crystals to date show their
fingerprints. The possibility of perfect SτB in the presence of a drive, dissipation, and noise remains an open
question.
The outlines of a possible answer to this question are
provided by deep results from theoretical computer science and non-equilibrium statistical physics. As emphasized, SτB is fundamentally a form of ergodicity breaking, and there is a history of rigorous results from these
communities which show that ergodicity breaking can be
generically stable to noise (G´acs, 2001; Toom, 1980). In
that context, the motivation was to understand whether
“reliable systems can emerge from unreliable components” (Von Neumann, 1952). The answer to this question is inextricably linked to the physical possibility of the
most radical form of ergodicity breaking of all: classical
and quantum error correction. From this perspective, if
purely dissipative time crystals are a form of engine, and
MBL time crystals a type of idealized perpetual motion,
then SτB in open systems is an embryonic example of an
error-corrected computer program: repeatedly applying
the same “NOT” operation to all registers, the computer
settles into the period-2 output ...0101010101....
II. WHAT DEFINES A TIME-CRYSTALLINE PHASE OF
MATTER?
Discrete SτB leads to regular and long-lived oscillations with a period which is a multiple of the drive’s.
Oscillations in general, however, are ubiquitous throughout nature, so in this section we will formalize when
such behavior signals the emergence of a genuine phase
of matter. Our starting point is any dynamical system
(Birkhoff, 1927; Katok and Hasselblatt, 1997; Strogatz,
5
2018) whose state x evolves under a discrete-time update
rule Φ : x → Φ(x). The state of the system at time-step
t is thus x(t) = Φ(t)
(x(0)), where the superscript denotes
iteration. The time-independence of Φ implies there is
a discrete time-translation symmetry. While the notation highlights a discrete time-step, Φ may arise from
viewing a continuous-time system “stroboscopically.” In
the context of classical and quantum dynamics defined
by time-periodic Hamiltonian H(t + T) = H(t), x is the
classical or quantum state, and Φ corresponds to integration of Hamilton’s equations or the Schrodinger equation
over one period of the drive.
The dynamics exhibit m-fold time-translation symmetry breaking if there exists a local observable O which
exhibits periodic oscillations out to infinite times for a
measurable volume of initial conditions x:
limτ→∞
1
τ
Xτ
n=1
O(Φ(mn)
(x)) 6= limτ→∞
1
τ
Xτ
n=1
O(Φ(mn+p)
(x))
(3)
where 0 < p < m corresponds to the m-phases of the orbit, with equality restored for p = m. A time-crystal thus
“remembers” which of m initial conditions it is in. This
implies that SτB is a particular form of ergodicity breaking (Cornfeld et al., 2012; Sinai, 1959; Walters, 2000): the
time-averaged behavior of the m-fold iterated map Φ(m)
depends on the initial condition. This behavior has been
called “asymptotic periodicity” in the literature on classical many-body dynamical systems (Lasota et al., 1984;
Lasota and Mackey, 2013; Losson and Mackey, 1996).
While Eq.(3) implies infinitely long-lived oscillations, we
may also consider a relaxed condition in which the time
scale τ remains finite but diverges exponentially with a
control parameter such as the drive frequency or temperature. This will be the case for “prethermal” (Sec. IV.D)
and “activated” (Sec. V.A) time-crystals, respectively.
We emphasize that SτB does not require that each
state x itself undergoes perfectly periodic motion, only
that there is an observable O which oscillates on average.
For example, in the context of a single variable x, the observable O(x) = sign(x) might exhibit regular oscillations
even while the motion of x itself is quite chaotic. This
accounts for the fact that we rarely have direct access to
the microstate of the system, only coarse-grained measurements. This limitation also motivates the requirement that oscillations be observable for a finite volume
of initial conditions, over which we rarely have exact control. Taken together, an equivalent formulation of Eq.(3)
takes a statistical point of view by considering the evolution of distributions over microstates ρ(x); we return to
this formulation in our discussion of stochastic systems
in Sec. V.
Even a single degree of freedom can trivially exhibit
SτB: take for example the map Φ(x) = −x. The problem gains its richness when we demand stability: SτB is a
property of a dynamical phase of matter if it is robust to
any small locality-preserving perturbation of either the
initial condition x or the dynamics Φ. Under the perturbation Φ(x) → −x(1 − ), for example, oscillations are
damped at times beyond τ ∼ 
−1
, and SτB is destroyed.
When discussing stability, we need to be clear which
class of perturbations we demand stability against. Correspondingly this defines different possible classes of
SτB phases — Hamiltonian, unitary, Langevin, quantum Lindladian, etc. — which would exhibit SτB robust
to arbitrary small perturbations within that dynamical
class. Depending on how broadly or narrowly we define
stability, we will have more or fewer examples, but weaker
or stronger implications.
A. Illustrative examples
The requirements surrounding Eq. (3) contain several
subtleties, so it will prove helpful to walk through several
illustrative examples of “is X a time-crystal” with these
in mind. We first focus on examples which do exhibit
oscillations (and are interesting in their own right), but
which do not satisfy the strict requirements of Eq.(3).
Consider first the dynamics of an undriven oscillator
H =
p
2
2m +
ω
2
0
2m q
2 +

4
q
4
. Obviously any initial condition x = (q, p) will oscillate forever - do such oscillations constitute a discrete time-crystal? Since H is
time-independent, for the purposes of testing Eq. (3) we
may choose to stroboscopically observe the dynamics at
whichever period T we suspect harbors the oscillations
(say T = 2π/ω0). However, stability requires us to account for the non-linearity , which causes the oscillation
frequency to depend on the amplitude of the initial condition. As a result, there is no fixed period T for which
Eq. (3) is satisfied for a finite volume of initial conditions:
a generic ensemble of states will instead dephase, with no
SτB after some characteristic time τ .
The time scale τ for such dephasing may be large, in
which case the dynamics may appear to exhibit SτB in
practice even while they do not satisfy Eq. (3) in principle. Consider for example the AC-Josephson effect,
H = −EJ cos φ + 2eV n +
n
2
2C
(4)
Here φ is the superconducting phase difference across a
Josephson junction, which is conjugate to the Cooper
pair number n; EJ is the Josephson energy for the tunneling of a pair across the junction, C is the junction capacitance, and V is the voltage difference across the junction.
For a large junction the capacitance approaches C = ∞,
and the equations of motion then give φ(t) = φ0 + 2eV t,
implying the supercurrent Is = ˙n = EJ sin(φ) oscillates
indefinitely in response to a DC voltage. However, for
the generic case in which C is finite, a shift of variables
from n → n−2eV C brings H to the form of a pendulum
6
Thermally Activated
Low temperature à dissipation dominates
E.g. AC-driven charge density wave materials,
parametrically driven coupled non-linear pendula
Toom / Gacs Models
“Error correction” à breaking of ergodicity
Open / Stochastic Systems
Temperature, T = 0 Temperature, T > 0
Time crystalline order survives to ⌧ ! 1
Dissipative Dynamical Systems
Damping / friction à perturbations to either
the state or the dynamics decay rapidly
E.g. coupled logistic maps as a realization
of a dissipative many-body time crystal
VOLUME 52, NUMBER 25 PHYSICAL REVIEW LETTERS 18 JUNE 1984
25-
C?:
bQ
NbSe~
T=42K 1/2
2/5 2/5
(aj V,(=SOmV
1/2 1/1
2/5
2/3
C3
C:
CD
CD
J,
15-
50=
20-
I5-
-20 -10 I I I
0
sample voltage V (mV)
I
10 20
FIG. 1. Differential resistance vs dc sample voltage (a) with and (b) without applied rf voltage at 25 MHz. The peaks
in (a) correspond to steps in the direct I- V curve. A few peaks are identified by p/q (see text).
sured with and without externally applied rf voltage
at co,„t/2n = 25 MHz. For the rather low rf voltage
used here, ET is not reduced from the value in the
absence of rf, but there appears a whole family of
peaks at impressed dc current such that
p~ext = q int~ (3)
where p and q are integers. The ratio cu;„$2rrIcDw
was found to be 30 MHz cm2/A in agreement with
earlier studies. ' A few of the peaks are identified
by p/q in the figure. The identifications were confirmed for several p/q by plotting Icnw vs co,„, and
checking that the slopes were indeed p/q times that
for the fundamental. The features with small p and
q are more conspicuous, being both taller and wider. Figure 1 is a typical trace. By varying V,f and
~e„,, either more or fewer steps can be observed.
While the dependence on these parameters is not
strong, substantially increasing or decreasing either
V,f or co,„,significantly reduces the number of steps
which can be observed.
The steps with q =1, p ~ 1 have been studied
previously " and are well known to arise from frequency locking between the internal CDW (or
Josephson) frequency rv;„, and all harmonics pt0, „, of the applied rf field. The harmonics of m, „, are
induced by the inherent nonlinearity of the system.
Direct spectral analysis of the current oscillations'
in the absence of applied rf reveals rich harmonic
current, with intensity of the harmonics qco;„, decaying slowly with q. Hence it is natural to interpret
the peaks as regions in which any harmonic of the
internal frequency locks to any harmonic of the
external field. ' To the extent that mode locking
within such regions is complete, the CDW is unable
to respond to changes in the applied dc voltage, and
the resistance rises to that of the normal electrons
alone. In the present experiment, the steps have
lower resistance than the normal electrons, indicating that the locking is not complete. The tendency
to lock is weaker for larger p and q.
It is largely agreed that complete mode locking
occurs for Eq. (2) only because of the inertial
term. ~' ' In NbSe3 the inertial term is negligible
up to several hundred megahertz. ' The argument,
based on the frequency-dependent conductivity
2278
⌧ ⇠ e/kBT Time crystalline order persists for
E.g. cellular automaton models (Gacs model in 1D,
Toom model in 2D) as many-body time crystals
Classical Langevin / Quantum Linbladian
Time crystalline order survives to ⌧ ! 1
FIG. 2 Schematic depicting strategies for stabilizing time crystalline order in periodically-driven, open systems evolving via
stochastic dynamics. Dissipative non-linear dynamical systems have long been known to exhibit stable, many-body time
translation symmetry breaking. Indeed, coupled map lattices can satisfy all of the stated requirements for being a discrete time
crystal. The key ingredient for the stability of SτB in this setting is a generalized version of dissipation—effectively, one can
think of the microscopic dynamics in such systems as being coupled to a zero temperature bath (alternatively, one can say that
the microscopic dynamics are not information- or measure-preserving). This ensures that a finite volume of initial conditions
contracts towards, for example, a period-doubled fixed point (Sec. II.A). The stability of time crystalline order in many-body
systems coupled to a finite temperature bath are significantly more subtle. For example, in classical Langevin dynamics or
quantum Linbladian dynamics, at any T > 0, dissipation always comes with noise. In such systems (e.g. finite temperature,
parametrically-driven, coupled non-linear pendula), at low temperatures, time crystalline order can survive for an “activated”
time-scale ∼ e
∆/kBT
(Sec. V.A). Somewhat remarkably, by considering more generic stochastic dynamics (i.e. probabilistic
cellular automata), it is possible to realize finite-temperature, time crystalline order with an infinite lifetime (Sec. V.E).
whose behavior is similar to the non-linear oscillator discussed above. The time scale for the resulting dephasing
τ =
p
C/EJ may be large - though it is worth pointing
out that this dependence is not an exponential. In experiments, Josephson junctions are generally resistively
shunted, and related interesting phenomena arise in this
open context as will be discussed in Sec. V.
Another interesting limit of Eq.(4) is EJ = 0, in which
case H has an internal U(1) phase symmetry which guarantees that φ˙ = 2eV + n/C remains constant. In this
case T = 2π/φ˙ This is an example of SτB which “piggybacks” on the spontaneous symmetry breaking of an unrelated internal symmetry. Equivalent examples are superfluids at non-zero chemical potential or an XY magnet in a perpendicular field. Such systems have a U(1)
order parameter that precesses in time for generic initial
conditions. The precession is unobservable (for example
Is = 0) unless the U(1) symmetry, which makes all angles equivalent, is broken. But in the absence of U(1)
symmetry, there is no barrier to energy dissipating from
the macroscopic precession of the order parameter into
the internal motion of its many-body constituents. At
long times the system then relaxes to a state (e.g., vanishing particle number in the superfluid or spin aligned
with the field in the magnet) wherein macroscopic motion ceases. To navigate this dichotomy, one must shield
the system from explicit symmetry breaking apart from
brief, intermittent measurement events, as in the experiment of Urbina et al., 1982. In this case, SτB is stable
only to perturbations which preserve the internal symmetry. In contrast, we will find that a stronger form of SτB
is possible which depends only on the time-translation
symmetry itself.
A many-body example which does satisfy all the requirements surrounding Eq. (3) is period doubling in deterministic dissipative systems. An iterated map x →
f(x), such as the logistic map,(Strogatz, 2018) provides
an idealized model of the unit-time evolution of such a
system. Taking for example f(x) = −x(1 + a − x
2
),
there is a basin of attraction of initial states that settle into a limiting oscillation between x = ±
√
a when
a > 0. This simple one-body example can be promoted
7
to a many-body model (a “coupled map lattice”) by
considering an array of variables xi which evolve under
Φ : xi → f(xi) + v(xi−1, xi
, xi+1) with some generic local interaction v. The behavior of coupled map lattices is
very rich, since they include cellular automata (Gutowitz,
1991) as a special case (Bunimovich and Sinai, 1988;
Kaneko, 1984, 1992; Kaneko and Konishi, 1987; Kapral,
1985). Coupled map lattices can support collective subharmonic responses (Gielis and MacKay, 2000; Losson
and Mackey, 1996; Losson et al., 1995) which are stable
to smooth perturbations of f or v.
III. FLOQUET HAMILTONIAN SYSTEMS
As noted above, if we consider systems with dissipation but no noise, as for example a coupled map lattice, it
is relatively straightforward to obtain stable, many-body
SτB. This is the classical zero-temperature limit of the
general open system problem that we discuss at length
in Section V. These systems illustrate that the existence
and stability of time crystals depends strongly on the
class of dynamical system considered (open, closed; classical, quantum). The presence of dissipation leads to
a fixed-point orbit about which the linearized dynamics
have eigenvalues |λ| < 1, so that a finite volume of initial
conditions contracts towards the fixed point. In contrast,
for the canonical transformation which arises from integrating Hamilton’s equations over one Floquet period,
the eigenvalues always come in conjugate pairs λ1λ2 = 1
in order to ensure that the phase-space volume dq ∧ dp
is preserved in accord with Liouville’s theorem. In the
section, we discuss why stable SτB, i.e. an infinitelylong-lived time crystal, is not expected to occur in such
a situation.
A. Faraday waves
To illustrate why Hamiltonian structure makes the
possibility of SτB considerably more challenging, it is
helpful to consider the concrete example of Faraday-wave
instabilities in shaken surface waves. Faraday observed
that when a container of water with a liquid-air interface is shaken vertically at frequency ωD, surface-waves
develop which oscillate at frequencies ω =
n
m ωD, which
are rational subharmonics of the drive (Faraday, 1831;
Rayleigh, 1883a). The sub-harmonics can be understood
as standing-wave modes that are forced via parametric
resonance (Rayleigh, 1883b). A precise mathematical
understanding of the instability is obtained by linearizing the incompressible Euler equations for surface waves
(Benjamin and Ursell, 1954) in the presence of periodic
acceleration. This reduces the problem to a set of “Mathieu equations” for each Fourier component of the surface
height q,
q¨k = −[ω
2
k + δk cos(ωDt)]qk (5)
where qk is the amplitude of the surface-wave at wavevector k, ωk is the natural frequency of the surface
wave, and δk is proportional to the driving amplitude.
The Mathieu equation features an exponentially-growing
solution (which precisely looks like a subharmonic response) of the approximate form ∼ e
tΓ cos(tωD/2 + θ)
when a mode satisfies ωD ∼ 2ωk (McLachlan, 1947).
As we will discuss, the non-linearity then regulates the
blow-up and stabilizes SτB. Since the Euler equations are
Hamiltonian (Olver, 1982), it might seem that Faradaywave instabilities then provide a Hamiltonian example of
SτB.
However, while this analysis implies a linear subharmonic instability, it does not resolve whether the motion at long times is an example of SτB in the strong
sense. While the non-linearities which are generically
present have the favorable property of regulating the exponential blow-up, they also couple different k-modes.
A generic initial condition will contain some energy in
these high-k modes, which will then act as an effectively
noisy force on the motion of the k mode in which one is
hoping to observe stable SτB. The key question can then
be summarized as follows: Does SτB survive when treating the Faraday wave problem as a genuine non-linear
many-body system, and if not, what governs the autocorrelation time of the long-lived subharmonic response
manifestly seen in experiments?
B. Floquet Hamiltonians and emergent symmetries
In order to answer this question, it will prove helpful to walk through a specific example and to develop
some intuition along the way. To this end, we will work
through the example of a shaken non-linear pendulum
(i.e. a parametrically driven non-linear oscillator); for a
single pendulum (and even in the few-body case), we
will see that one naturally gets stable SτB as a consequence of the Kolmogorov-Arnold-Moser (KAM) theorem. (Givental et al., 2009; Kolmogorov, 1954; M¨oser,
1962) In a truly many-body system, however, SτB becomes unstable. We will argue that there is an intuitive,
general, mechanism underlying this obstruction: ergodicity. Along the way, we will introduce and develop a
particularly important construct — namely, the Floquet
Hamiltonian — which will provide a unifying framework
for understanding many versions of SτB in closed Hamiltonian systems (both quantum and classical).
Consider the Hamiltonian for a shaken non-linear pendulum:
H(q, p, t) = p
2
2
+
ω
2
0
2
(1 + δ cos(ωDt))q
2 +

4
q
4
. (6)
8
EMBER 2018
of a discrete time crystal and to draw
 host of superficially similar-looking
librium phenomena,10 some of which
ore (see the article by Ray Goldstein
ime crystal—and what isn’t
symmetry breaking manifests itself in
er a possible initial transient period,
me oscillations with a period longer
No entropy is generated by the lateer: The oscillations remain in phase
ances and times.
 more precise is a bit subtle. When
a$er, one typically starts with a pretate, but not in discrete time crystals:
ms do not have a ground state. Again,
crystals helps. Consider a Floquet
period T, so that for any time t the
s H(t +T)=H(t). The discrete spatial a one-dimensional spatial crystal
ving a quasi-momentum that is only
ere a is the period of the crystal la$ice.
 time-translation symmetry of a perieads to eigenstates having a quasied modulo Ω≡2π/T, and there is no
minimum value of the quasi-energy.
TSB in periodically driven, nonequibe cast in terms of ground-state or
ourselves to ground-state properties,
frequency ω≠Ω—a requirement for
rly easily. Even for a simple harmonic
oscillator, if our initial state is a superposition of two eigenstates then the system will naturally exhibit oscillations at a frequency given by the difference between the eigenstate energies. But in most systems, a generic initial state will not lead to
late-time oscillations with ω≠Ω. So any good definition of
TTSB in Floquet systems must generalize the ground-state or
equilibrium notion of spontaneous symmetry breaking in such
a way that the oscillatory behavior does not depend on the
choice of initial state.
That requirement—and thus a precise definition of TTSB in
periodically driven systems—can be stated in a remarkably
compact form: A discrete time crystal is a state of ma$er in
which the Floquet eigenstates are necessarily “cat states,” that
is, entangled superpositions of macroscopically distinct states.
One immediate corollary is that because any initial physical
state we can prepare must be a superposition of such Floquet
cat states, all preparable initial states will exhibit oscillations.
Let us further unpack that definition. Since the Floquet
eigenstates of a discrete time crystal aren’t preparable, we can
readily distinguish the discrete time crystal from, for example,
a simple harmonic oscillator. As mentioned above, whether the
harmonic oscillator displays time-periodic behavior depends
strongly on the choice of initial state one prepares, and most
importantly, nothing prohibits us from preparing a harmonic
oscillator in its ground state. By stark contrast, in a discrete
time crystal every physically preparable initial state will exhibit oscillations at late times.
The key features of discrete time crystals explicitly distinguish them from a multitude of other systems (see the table on
page 46) that exhibit oscillations with unexpected periods.10
TIME
Y DRIVEN SYSTEM. In this schematic
t how two of the spins (black and green)
oscillating external source (dashed blue
ient behavior, the spins fall into lockstep
e drive frequency. Such a subharmonic
a discrete time crystal: Its periodicity
nslation symmetry of the drive.
TIME FIGURE 2. CRYPTO-EQUILIBRIUM IN A DISCRETE TIME CRYSTAL.
In a 2T-periodic time crystal, the spin system’s overall orientation
flips during each driving period, so it takes two periods for the spins
to return to something resembling their initial state. But to someone
viewing the system at fixed intervals (that is, stroboscopically) from
a frame of reference that flips with the spins, the system appears to
be in equilibrium, and it exhibits many features of an equilibrium
system; no entropy is generated and oscillations need no other
 inputs to sustain them. We therefore say the system is in cryptoequilibrium.
MARKO RADUNOVIC ©123RF.COM
Fig. 4. Level curves of the resonant Kamiltonian, K!
, as seen in the !}> plane. The resonance band is bounded by action values,
>+1.4 and >+2.8.
Fig. 5. Numerically generated PoincareH map induced by solutions of the non-linear Mathieu equation: ""0.25, #"0.05, $"2.0, and
%"1. The solution is strobed at times t
!
"n2!/$, n"1, 2, 3,2 .
Using the resonance Kamiltonian, K!
, we obtain analytic expressions for the location of equilibrium points
and the width of the resonance band. We do not examine the dynamics in the stochastic layers arising from
the intersection of the invariant manifolds of saddle points, since the integrable nature of the unperturbed
system is preserved under the perturbation method.
6.1. Location of equilibrium points
Consider the resonance band associated with periodic orbits in 2m : 1 resonance with the parametric
forcing. The band emerges from a resonant torus * an invariant closed curve of the unperturbed PoincareH
58 R.S. Zounes, R.H. Rand / International Journal of Non-Linear Mechanics 37 (2002) 43}73
P
Q
(a) (b)
FIG. 3 (a) Schematic depiction of a time-dependent rotating frame, which transforms the original time-dependent H(t)
into the time-independent Floquet Hamiltonian, HF . Timetranslation symmetry breaking (here with period m = 2)
can be understood as spontaneous symmetry breaking of an
internal Zm-symmetry of the Floquet Hamiltonian. Figure adapted from (Yao and Nayak, 2018). (b) Contours
of equal “quasi-energy” HF (Q, P) for a non-linear parametric oscillator near a 2:1 resonance. The original coordinates of the oscillator q, p are related to the coordinates Q, P
through a time-dependent canonical transformation given approximately by Eq. (7). The two minima of HF , at which
(Q, P) are time-independent, map back to the two exactlyperiod doubled orbits, q∗(t) = −q∗(t + T0). As predicted by
Eq.(11), time-translation symmetry manifests as a Z2 symmetry HF (Q + π, P) = HF (Q, P). Figure adapted from Fig. 4
of (Zounes and Rand, 2002).
To connect to the Faraday wave discussion above, the
reader may think of this pendulum as a specific k-mode,
where we are now explicitly accounting for the nonlinearity but neglecting the inter-mode coupling. The
linearized equations of motion give rise to the Mathieu
equation [c.f. Eq. (5)] and the goal, with respect to time
crystalline order, would be to prove that the non-linearity
stabilizes SτB.
1. The rotating frame: constructing the Floquet Hamiltonian
Near a period doubled solution of Eq. 6, one expects on
physical grounds that trajectories should approximately
take the form
q(t) − ip(t) = p
2P(t)e
i(ωDt/2+Q(t)) (7)
where Q(t), P(t) are slowly varying in comparison to ωD.
The transformation that takes (q, p) → (Q, P) is a timedependent canonical transformation, which we denote by
K0(t); this transformation can be thought of as taking
the system to a particular “rotating frame” (Fig. 3a).
Note that the period of the rotation is sub-harmonic,
K0(mT) = K0(0) (in the period-doubled case, m = 2).
In the rotating frame, the Hamiltonian, H(Q, P, t) is
still time-dependent, but the natural frequencies of the
system (i.e. those which govern the slowly-varying motion of Q(t), P(t)) are now off-resonant with ωD. Thus,
one can attempt to follow up with a second transformation in order to generate a completely time-independent
“Floquet Hamiltonian”: HF (Buchleitner et al., 2002;
Else et al., 2017, 2020a; Holthaus, 1995). This second
transformation takes the form of a so-called Magnus expansion and the composite transformation is given by
K(t) = Kmagnus(t) ◦ K0(t), again with K(mT) = K(0).
In summary, the strategy is to find a canonical transformation K(t) : (q, p) → (Q, P) such that the transformed
Hamiltonian HF (Q, P) is time-independent. This idea
that H(q, p, t) might actually be equivalent to an equilibrium system (i.e. governed by HF ) in an appropriate
time-dependent rotating frame is referred to as “cryptoequilibrium” in (Else et al., 2020b; Yao and Nayak, 2018).
We emphasize that a-priori, the Magnus expansion
may not converge, in which case the pair of objects
{K(t), HF } need not exist — this will be the precise obstruction to stable SτB in the many-body Faraday-wave
case. Note that in the quantum setting (which we will
return to in just a few paragraphs), one can, in principle, always define a Floquet Hamiltonian by taking the
logarithm of the Floquet unitary; thus, in this case, one
should replace the “need not exist” from the previous
sentence with the fact that HF will be highly non-local.
As a preview, we note that the distinction between a
true discrete time crystal (Sec. IV.B) and the prethermal
discrete time crystal (Sec. IV.D) can precisely be understood as whether the Magnus expansion converges. In
the former case, it does and one has a well defined Floquet Hamiltonian, HF , while in the latter case, it almost
does, leading to:
H(Q, P, t) = Heff(Q, P) + V (t). (8)
Here, Heff is an effective Hamiltonian that captures the
system’s stroboscopic dynamics for exponentially long
time-scales and V (t) is the (exponentially small) residual time-dependence which cannot be “rotated” away by
the Magnus expansion.
The concept of a “rotating frame” transformation in
the quantum case is completely analogous. In particular,
within the quantum setting, the dynamics are captured
by a unitary time evolution operator:
U(t1, t0) = T exp 
−i
Z t1
t0
H(t)dt
, (9)
where T represents time-ordering. In this case, K(t)
is a unitary transformation chosen such that the timeevolution operator U(t1, t0) decomposes as
U(t1, t0) = K
−1
(t1)e
−i(t1−t0)HF K(t0) (10)
with K(mT) = K(0) and HF suitably local. K(t) is referred to as the “micromotion,” since it contains the components of the dynamics at harmonics of ωD/m, while
the “slow” part of the motion resides in HF (Buchleitner
et al., 2002; Bukov et al., 2015; Eckardt and Anisimovas,
2015; Rahav et al., 2003; Shirley, 1965; Zel’Dovich, 1973).
9
When restricting to the stroboscopic dynamics, the “Floquet unitary” which implements a single discrete time
step is given by UF = U(T, 0) = K−1
(T)e
−iTHF K(0). To
ensure that the connection to the notation in Eq. 3 is
clear, we note that Floquet unitary, UF, then furnishes
the dynamical map Φ which acts on the quantum state
x = |ψi.
2. Time translation symmetry breaking as internal symmetry
breaking of the Floquet Hamiltonian
If the micromotion is periodic, K(T) = K(0), there
can be no SτB, since the stroboscopic dynamics become canonically equivalent to the un-driven dynamics
of HF , and SτB is forbidden in equilibrium (Bruno,
2013; Watanabe and Oshikawa, 2015). But in a timecrystal, the frame rotates subharmonically (Fig. 3a),
i.e. K(mT) = K(0), and the transformation X =
K(0)K−1
(T) is non-trivial. The transformation X then
plays a crucial role since it permutes through the m cycles of the sub-harmonic response. In the specific case of
the shaken non-linear pendulum [c.f. Eq. (7)], for example, X : (Q, P) → (Q + π, P). We will expand upon this
discussion in the next subsection (Sec. III.B.4).
Under rather general conditions, the Magnus expansion can be constructed to ensure that X =
K(nT)K−1
(nT +T) is independent of n (Else et al., 2017,
2020a; Machado et al., 2020), which then ensures that
Xm = I. Substituting Eq. (10) into the time-translation
symmetry U(T, 0) = U(2T, T), one finds that
X−1
e
−iTHF X = e
−iTHF . (11)
In other words, X is an internal Zm symmetry of the Floquet Hamiltonian (Buchleitner et al., 2002; Else et al.,
2017; Holthaus, 1995; von Keyserlingk et al., 2016).
While the emergence of an internal symmetry may seem
mysterious, it is really just a re-expression of the original discrete time-translation symmetry in a frame which
is rotated by X at each step (Fig. 3a). In (Else et al.,
2020a), this intertwining is referred to as “twisted timetranslation”. However, the emergence of such a symmetry was pointed out well before the recent interest in SτB;
see for example the extensive literature on non-spreading
wavepackets in periodically driven systems. (Buchleitner
et al., 2002; Holthaus, 1995; Holthaus and Flatt´e, 1994).
The existence of a Floquet Hamiltonian HF and an
emergent symmetry X immediately leads to the possibility of SτB. In particular, suppose that the dynamics of HF spontaneously break the X symmetry. Intuitively, this means that the state space breaks up into
m “superselection” sectors which are permuted by the
action of X but which are not connected by evolution
under HF . In the rotating frame, a trajectory thus
gets stuck within a sector, and mapping back to the lab
frame using K−1
(t), one finds that the average behavior will oscillate with period m. More rigorously, symmetry breaking implies that there are m different initial conditions yj = (Qj , Pj ) which are related by the
symmetry, yj+1 = Xyj . The time-averaged behaviors of
these different initial conditions are distinct (in the rotating frame), e.g., there are local observables O with
O¯(yj ) ≡
1
τ
Pτ
n=0 O(yj (nT)) 6= O¯(yj+1). Transforming
back to the lab frame, xj (t) = K−1
(t)yj (t) and substituting in the definitions, one immediately finds that the
definition of time-crystalline order [c.f. Eq. (3)] is satisfied.
One thus arrives at a correspondence between m-fold
SτB and the more familiar notion of Zm-spontaneous
symmetry breaking with respect to HF (in the rotating frame). This illustrates a general principle of all
closed Hamiltonian many-body time-crystals discovered
thus far (Fig. 1): In a Hamiltonian time-crystal, the discrete time-translation symmetry of H(t) manifests as a
spontaneously broken internal Zm-symmetry of the Floquet Hamiltonian HF (Else et al., 2017, 2020a; von Keyserlingk et al., 2016). In a sense this bring us back full
circle to our starting inspiration, the Landau paradigm
(Sec. I), with the crucial replacement H → HF .
3. The spectral perspective
While the above formalism applies equally well in the
classical and quantum settings, in the quantum case an
equivalent definition can be given in terms of the spectral
properties of the Floquet operator UF alone (Buchleitner et al., 2002; Holthaus, 1995; Sacha, 2015): a discrete
time crystal is a phase of matter in which the eigenstates
of UF are necessarily “cat states,” i.e. superpositions of
macroscopically-distinct states (Else et al., 2016). This is
a direct generalization of the statement that when a conventional symmetry is spontaneously broken in an equilibrium system, the low-energy eigenstates that transform simply under the symmetry (e.g. eigenstates of the
center or Cartan sub-algebra (Fulton and Harris, 2013)
of the symmetry group) are necessarily cat states.
To unpack this definition we investigate the implications of Sec. III.B.2 for the “Floquet eigenstates”
UF |εF i = e
−iT εF |εF i. Here the “quasienergies” εF are
defined modulo the driving frequency εF ≡ εF + ωD. As
discussed, UF exhibits SτB when there is a decomposition UF = Xe−iTHF for which HF spontaneously breaks
the symmetry [X, HF ] = 0. In the thermodynamic limit,
spontaneous symmetry breaking implies that the eigenstates of HF come in degenerate pairs permuted by the
symmetry, X |↑i = |↓i (we focus on X2 = 1 for simplicity) 1
. However, in a finite system, the eigenstates of HF
1
In conventional symmetry breaking, only eigenstates with energy
10
must simultaneously diagonalize X, so they come in pairs
|±i = √
1
2
(|↑i ± |↓i with eigenvalues 
± =  ± ∆ which
are split by an amount ∆ ∼ e
−L/ξ which is exponentially
small in the system size L if the system is to exhbit true
SτB. The eigenstates of HF are thus “cat states,” since
the constituent |↑ / ↓i are macroscopically distinct. The
quasienergies of UF are then obtained by including their
eigenvalue under X: 
+
F = +∆, and 
−
F = −∆+ωD/2.
The spectrum of UF thus consists of pairs of cat states
with eigenvalues that differ by ωD/2 up to exponential
accuracy in L.
To relate this spectral property back to Eq. (3), note
that an initial state |xi will generically have amplitude
on both the |+i and |−i states of each pair. Due to
the eigenvalue pairing, the system will thus coherently
oscillate at frequency ωD/2, up to a dephasing time τ ∼
∆−1 which diverges exponentially in L.
4. Application to many-body parametric resonance
Let us now see how the formalism from
Secs. III.B.1, III.B.2 plays out for a single parametrically driven non-linear pendulum [c.f. Eq. 6].
Chirikov, 1979 and Zounes and Rand, 2002 showed
that HF (Q, P) indeed exists within a finite volume of
phase space (calling it the “resonance Kamiltonian”),
and that courtesy of the KAM theorem, its existence
is stable to small perturbations. The contours of equal
“quasi-energy” HF (Q, P) are shown in Fig. 3b. As
aforementioned, we see that HF exhibits a Z2-symmetry,
X : Q → Q + π, which exchanges two local minima
enclosed by a separatrix. The detailed construction of
K(t) is quite involved, but the approximate intuition is
as follows: One starts with the canonical transformation
in Eq. (7), and removes the residual time dependence
order-by-order through a sequence of transformations
whose convergence is guaranteed by the KAM theorem.
The two minima of HF , Q, P = (±
π
2
, P∗), are fixed
points of HF ; mapping back to the lab frame, one
obtains two precisely period doubled orbits related by
time translation, K−1
(t) : (±
π
2
, P∗) → q∗(t ± T /2), p∗(t).
Small deviations from the minima circulate around
quasi-energy contours, corresponding to slow oscillations
about the period doubled motion. Similar behavior
is seen in other periodically driven problems, such as
the kicked rotor model, whose stroboscopic motion Φ
reduces to Chirikov’s standard map,(Chirikov, 1979) or
densities below the symmetry-breaking temperature Tc have this
structure. However, if many-body localization is able to exist in
Floquet Hamiltonians (Ponte et al., 2015; Sels and Polkovnikov,
2021; Suntajs ˇ et al., 2020), it is believed that symmetry breaking
must manifest at all energy densities (De Roeck et al., 2016;
Moudgalya et al., 2020; Sahay et al., 2021).
a particle bouncing off an oscillating mirror(Holthaus,
1995; Holthaus and Flatt´e, 1994). In this 0D case, the
SτB arises because KAM stability allows the quasienergy to “split up” the {Q, P}-space into disconnected
basins (Fig. 3b), rather than because of a collective
phenomena. Furthermore in 0D there is long-range
order in time, but not in space, and as such the reader
may prefer not consider this case a time crystal. This
analysis also illustrates why the quantum version of
a parametrically-driven non-linear oscillator will not
feature infinitely long-lived SτB: while a quantum
Floquet Hamiltonian with a Z2 symmetry may exist, for
any finite barrier height there will be quantum tunneling
between the two minima at a rate ∼ 1/τ . This leads to a
unique Z2-symmetric steady state, and the subharmonic
response will have a correlation time of τ . (Buchleitner
et al., 2002; Holthaus, 1995; Holthaus and Flatt´e, 1994;
Sacha, 2015) analyze several examples of such quantum
subharmonic responses and provide estimates of the
tunneling rate, including a particle bouncing off an
oscillating mirror, a topic we will return to in Sec. IV.E.
The fly in the ointment comes when we attempt to
construct HF in the many-body setting. In particular,
let us consider an array of coupled pendula by adding a
nearest-neighbor interaction to Eq. 6,
H(q, p, t) = X
i

p
2
i
2
+
ω
2
0
2
(1 + δ cos(ωDt))q
2
i +

4
q
4
i

− g
X
hi,ji
(qi − qj )
2
. (12)
Physically, the reader can think of this as treating
the pendulum as a macroscopic object composed of
atoms (i.e. the Frenkel-Kontorova model (Kontorova and
Frenkel, 1938)). It differs from the Faraday problem in
the details of the dispersion and non-linearity, but is otherwise conceptually similar.
If the initial condition is uniform, qi
, pi = q, p, the
problem exactly reduces to Eq. (6) which we now know
exhibits stable period doubling. But stability for a
finite-volume of initial conditions requires one to consider initial conditions of the form, qi = q∗ + δqi
, in
which the δqi are small but independent. Using the language we introduced near Eq. 5, there is now weight
in the higher-k modes, qk, which are all-to-all coupled
through the P
i
q
4
i non-linearity, so the center-of-mass
mode (i.e. k = 0) cannot be examined in isolation. While
one can attempt to employ the same time-dependent
canonical transformation K(t) site-by-site, for generic initial conditions the coupling g(qi−qj )
2 will not be exactly
time-independent after this transformation; thus, since
the transformed Hamiltonian H(Qi
, Pi
, t) remains timedependent we cannot appeal to the conservation of HF
to ensure stability. One can attempt to remedy this by
adjusting the canonical transformation via a perturbative expansion in g, but there is a rather general reason
11
to expect this expansion will fail to converge in the thermodynamic limit: the ubiquity of ergodicity.
C. Ergodicity, destroyer of time-crystals
As we have discussed, Hamiltonian systems are distinguished from more general dynamical systems like coupled map lattices by the existence of a phase-space volume element, dµ = dq ∧ dp, which is invariant under the
dynamics, i.e., the dynamics are “measure preserving.”
An invertible measure preserving system is said to be ergodic if the only finite-volume subset A which is invariant
under the discrete-time update rule Φ (i.e. Φ(A) = A) is
the entire phase space. An equivalent statement is that
the orbit of any volume S
m Φ
(m)
(A) eventually fills all
of phase space (Cornfeld et al., 2012). Full ergodicity
is incompatible with the existence of a time-independent
HF (Q, P) because the conservation of the quasi-energy
HF partitions phase space into Φ-invariant quasi-energy
contours (though the dynamics may be ergodic within
each contour). A time-dependent many-body system
with a bounded state space is generically expected to
be ergodic in the thermodynamic limit. 2
Or, in the unbounded case: the generic fate of a driven,
many-body Hamiltonian system is to heat up. In an
ergodic system, Birkhoff’s Ergodic Theorem (Birkhoff,
1931; Cornfeld et al., 2012) equates a temporal average
of the sort defined in Eq. (3) with averages over the entire
phase-space. Thus SτB necessarily requires Φ(m)
to be
non-ergodic: a time-crystal “remembers” its initial condition for an infinitely long time because it is encoded in
the phase of the period-m oscillations. SτB is thereby
deeply connected with another profound phenomena: ergodicity breaking.
When the interactions are weak, or the driving is
strong, the time-scale required to explore all of phase
space can be very large, so in practice, SτB may persist
out to very long times τ . This behavior is sometimes
referred to as slow Floquet heating. While energy is not
conserved, in systems described by an effective Floquet
Hamiltonian [Eq. (8)], the quasienergy hHeffi will change
slowly due to the residual drive V (t), eventually allowing
the system to explore its full phase space. We will return
to such anomalously long time scales when we discuss
“prethermal” time-crystals in Sec. IV.D.
2 The ideas emanating from Boltzmann’s “ergodic hypothesis”
postulate that time-independent many-body systems are generically ergodic within each conserved energy shell.(Von Plato,
1991) This hypothesis relates to the Floquet setting by converting the time-dependent Hamiltonian H(t) into a timeindependent H = H(t) + πt, where (t, πt) are an additional
canonical pair living on the cylinder t ∼ t + T. If H is ergodic
on an energy shell, then the stroboscopic dynamics of H(t) are
fully ergodic.
The existence of such a long time scale is certainly one
ingredient in Faraday’s observation of period-doubling in
a system which is Hamiltonian. An additional role is
played by viscosity, which converts the high-k oscillations
of the surface into heat which is eventually dissipated
into the environment. When viscosity alone is added to
the equations of motion, the system is no longer measure
preserving and becomes analogous to the coupled map
lattices where true SτB is possible. However, this might
seem to be a contradiction, because viscosity is after all
a phenomenological treatment of microscopic degrees of
freedom which are themselves Hamiltonian! The key is
that at any finite temperature (energy density), a microscopic bath invariably generates noise in addition to
viscosity, as required by the fluctuation-dissipation theorem. Understanding the fate of SτB in the presence of
dissipation and noise is a particularly rich direction; we
will return to the possibility of such “open” time-crystals
in Sec. V.
To summarize, in dissipative dynamical systems like
the coupled map lattices, stable, many-body SτB is possible, and time-crystals in this context have a long history. But their realization in measure-preserving systems
which describe the universe at the microscopic level is far
more subtle. While stable SτB is possible in few-body
classical systems such as a parametric resonator (i.e. the
shaken pendulum example in Sec. III.B.4), their existence
in many-body systems requires, at minimum, a generic
mechanism for breaking ergodicity. In closed classical
systems, this is not thought to be possible except when
the system is fine tuned. This is where the magic of quantum mechanics comes in, through the remarkable physics
of many-body localization (MBL). MBL allows for stable ergodicity breaking in the thermodynamic limit, and
where there is ergodicity breaking, there will be timecrystals.
IV. CLOSED, PERIODICALLY-DRIVEN QUANTUM
SYSTEMS
A. Introduction to quantum Floquet phases
As noted above, ergodicity-breaking is necessary for
the stability of a time crystal. In fact, with the insights
of the previous section in hand, one can utilize almost any
generic, robust form of ergodicity-breaking to stabilize a
time crystal. However, this wasn’t immediately apparent when many-body localization (Abanin et al., 2019;
Nandkishore and Huse, 2015) was originally discovered.
Many-body localization occurs in 1D and, possibly, 2D
systems with strong quenched disorder and short-ranged
interactions (Choi et al., 2016; Smith et al., 2016). It represents a failure of the eigenstate thermalization hypothesis (Deutsch, 1991; Srednicki, 1994) that occurs when
disorder prevents equilibration by localizing the degrees
12
9 MARCH 2017 | VOL 543 | NATURE track the perturbation ε. This results in coherent beats and a splitting
in the Fourier spectrum by 2ε (Fig. 2a). When we add disorder −e iH3 3t
to the Floquet period, the single spins precess at different Larmor rates
(Fig. 2e) and dephase with respect to each other (Fig. 2b). Only on
adding Ising interactions −e iH2 2t , and hence many-body correlations,
the spin synchronization is restored (Fig. 2c, f).
The key result is that with all of these elements, the temporal
response is locked to twice the Floquet period, even in the face of
perturbations to the drive in H1. This can be seen clearly as the split
Fourier peaks from Fig. 2b merge into a single peak in Fig. 2c. This
represents the ‘rigidity’ of the DTC10, which persists under moderate
perturbation strengths. However, for large ε, the DTC phase disappears,
as evinced by the decay of the subharmonic temporal correlations and
the suppression of the central peak heights, as shown in Fig. 2d. In the
thermodynamic limit, these perturbations induce a phase transition
from a DTC to a symmetry unbroken MBL phase7–10, which is rounded
into a crossover in finite size systems.
The phase boundary is defined by the competition between the
drive perturbation ε and strength of the interactions J0. We probe this
boundary by measuring the variance of the subharmonic spectral peak
height, computed over the 10 sites and averaged over 10 instances of
disorder. Figure 3a shows the variances as a function of the perturbation ε, for four different interaction strengths. As we increase ε, the
variance growth distinctively captures the onset of the transition, with
increased fluctuations signalling the crossing of the phase boundary.
When the perturbations are too large, the crystal ‘melts’. The highest
variances correspond to the crossover points. Figure 3b shows the fitted
maxima of the variance curve, on top of numerically computed phase
boundaries with experimental parameters (see Methods for the fitting
procedure). The measurements are in agreement with the expDTC to time crystal ‘melting’ boundary, which displays approximlinear dependence on the perturbation strength in the limit of interactions10.
Figure 4 illustrates the amplitude of the subharmonic peakfunction of ε, for the four different applied interaction strengths. Ipresence of spin–spin interactions, the peak height falls off slowlyincreasing ε. This slope is steeper as we turn down the interastrength, in agreement with the trend of numerical simulations (inset). This is characteristic of the higher susceptibility to perturbaThis subharmonic peak height observable is expected to scalsimilar way as the mutual information10, and can serve as an oparameter. This connection also provides insight into the Flomany-body quantum dynamics, in particular the correlations or eglement underlying the DTC phase. Indeed, the eigenstates of the Floquet unitary are expected to resemble GHZ (Greenberger–HoZeilinger) or spin-‘Schrödinger Cat’ states8
. The initial product stthe experiment can be written as a superposition of two cat s↓↓…↓〉 = φ φ 〉+ 〉 x ( ) + −
1
2 , where φ 〉= ↓↓…↓〉 ± ↑↑…± (x1
2 These two states evolve at different rates corresponding to their retive quasi-energies, giving rise to the subharmonic periodic oscillaof physical observables. Such oscillations are expected to persincreasingly long times as the system size increases7,8,10.
In summary, we present the experimental observation of distime translational symmetry breaking into a DTC. We mepersistent oscillations and synchronizations of interacting spia chain and show that the discrete time crystal is rigid, or robuperturbations in the drive. Our Floquet-MBL system with long-interactions provides an ideal testbed for out-of-equilibrium quadynamics and the study of novel phases of matter that exist onlFloquet setting7–10,25–28. Such phases can also exhibit topological and can be used for various quantum information tasks, such as immenting a robust quantum memory26,29,30.
Online Content Methods, along with any additional Extended Data display itemSource Data, are available in the online version of the paper; references unithese sections appear only in the online paper.
Received 26 September 2016; accepted 10 January 2017.
1. Chaikin, P. & Lubensky, T. Principles of Condensed Matter Physics Vol. 1
(Cambridge Univ. Press, 1995).
2. Wilczek, F. Quantum time crystals. Phys. Rev. Lett. 109, 160401 (2012).
0 0.05 0.1
0.00
0.02
0.04
0.06
0.08
0 0.05 0.1
0.00
0.02
0.04
0.06
0.08
0 0.05 0.1
0.00
0.02
0.04
0.06
0.08
0 0.05 0.1
0.00
0.02
0.04
0.06
0.08
 H
Peak height variance (a.u.)
0.05
0
0.02
0.04
0.06
Perturbation, H
Discrete time crystal
Symmetry unbroken
0.025 0.075
H H H
   b
2J0 t
2
Figure 3 | Variance of the subharmonic peak amplitude as a signature
of the DTC transition. a, Variances of the central peak height, computed
over the 10 sites and averaged over 10 instances of disorder, for four
different strengths of the long-range interaction term J0. The crossover
from a symmetry unbroken state to a DTC is observed as a peak in
the measured variance of the subharmonic system response. Dashed
lines, numerical results, scaled vertically to fit the experimental data
(see Methods for detailed analysis procedures and possible sources of
decoherence). Experimental error bars, s.e.m.; a.u., arbitrary units.
b, Crossover determined by a fit to the variance peak location (filled
circles). Dashed line, numerically determined phase boundary with
experimental long-range coupling parameters10. Grey shaded region
indicates 90% confidence level of the DTC to symmetry unbroken phase
boundary. Interaction strengths are normalized to be unitless, referencing
to the fixed disorder accumulated phase π (ref. 10).
0.00 0.02 0.04 0.06 0.08 0.10 0.00
0.02
0.04
0.06
0.08
Peak height (a.u.)
Perturbation, H
H
0.00 0.04 0.08 0.12
0.00
0.02
0.04
0.06
0.08
0.10
Peak height
Numerical
simulations
Figure 4 | Subharmonic peak height as a function of the drive
perturbation. Main panel, the central subharmonic peak height in thFourier spectrum as a function of the perturbation ε, averaged over th10 sites and 10 disorder instances, for four different interaction streng(see key at top). Solid lines are guides to the eye. The height decreasesacross the phase boundary and eventually diminishes as the single peis split into two. Error bars, ±1 s.d. Inset, numerical simulations givenexperimental parameters.
© 2017 Macmillan Publishers Limited, part of Springer Nature. All rights reserved.
171Yb+
2 µm
(a)
9 MARCH 2017 | VOL 543 | NATURE | 223
LETTER RESEARCH
As shown in Fig. 2c, for θ= 1.034π, this lifetime increases with the
interaction time (τ1) and eventually approaches the independently
measured spin depolarization time ≈ µ ρ T 60 s 1 . This demonstrates that,
for sufficiently long interaction times, the observed periodic order is
limited by only coupling to the environment28. We associate this with
DTC order9–12. Within the DTC phase, the lifetime is essentially
independent of θ, indicating exceptional robustness (Fig. 2d).
We examined whether the observed periodic order could arise from
an accidental XY sequence14 or from inhomogeneous dephasing
resulting from the effective single-particle disorder in the dressed state
basis. To avoid the former, τ1 is always chosen as an integer multiple of
2π/Ωx. For the latter, although it has been shown that disorder
alone is insufficient for stabilizing a DTC phase in the absence of
interactions9–12, we verified this experimentally; implementing a rotary
echo sequence that reduces such dephasing, we find no change in the
lifetime of the DTC order and an enhancement in the subharmonic
response at late times (see Methods and Extended Data Fig. 1). In
principle, fast Markovian dephasing could also lead to apparent
periodic order at extremely small values of θ − π by eliminating
coherences along both yˆ and zˆ, leaving only xˆ polarization dynamics.
In such a case, the decay rate of periodic order should increase
quadratically with θ− π. However, this explanation is inconsistent with
the observed robustness of the lifetime of DTC order for a range of
θ−π values (Fig. 2d) and the independently measured dephasing rate
(see Methods).
To experimentally determine the DTC phase boundary, we focus on
the long-time behaviour of the polarization time traces (50<n≤100)
and compute the ‘crystalline fraction’, which is defined as the
ratio of the ν = 1/2 peak intensity to the total spectral power,
= =ν ν / /∑ν f S S ( 1 2) ( ) 2 2 (see Methods). Figure 3a shows f as a
function of θ for two different interaction times. For weak interactions
(τ1= 92 ns), f has a maximum at θ= π and rapidly decreases as θ
deviates by approximately 0.02π. However, for stronger interactions
(τ1= 275ns), we observe a robust DTC phase, which manifests as a
large crystalline fraction over a wide range 0.86π < θ< 1.13π. We
associate a phenomenological phase boundary with f = 10% and
observe that the boundary enlarges with τ1, eventually saturating at
τ1≈400ns (Fig. 3b). The phase boundary can also be visualized as the
vanishing of the ν=1/2 peak and the simultaneous emergence of two
incommensurate peaks (Fig. 3c).
The rigidity of the ν= 1/2 peak can be qualitatively understood by
constructing effective eigenstates of 2T Floquet cycles, including spin–
spin interaction. We approximate the unitary time evolution over a
single period as = U θ − τ T R ey iHeff 1 and solve for a self-consistent evolution
using product states as a variational ansatz. To this end, we consider
the situation in which a typical spin returns to its initial state after 2T,
ψ ψ 〉∝ 〉= ψ 〉 − − θ φ θ φ − (0) (2 ) T e e e e (0) i S i S i S i S y i x y i x
, and self-consistently
determine the interaction-induced rotation angle φ ≡ ∑ J r / S τ i j ij ij j 3 x 1
≈J S iτ ψ(0) ( ψ 0) x 1 , where ψ(0)〉 is the initial spin state and
J J i = ∑ /r j ij ij
3 (see Methods). We expect φi to change sign after each
Floquet cycle, because the average polarization 〈 〉 ψ ψ (0) ( Sx 0) should
be flipped. Intuitively, the self-consistent solution can be visualized as
a closed path on the Bloch sphere (Fig. 3d), where each of the four arcs
corresponds to one portion of the 2T-periodic evolution. When θ=π,
such a solution always exists. More surprisingly, even for θ≠ π a closed
path can still be found for sufficiently strong interactions,
Ji i τ θ 1 >2 − π ; in such cases, the deviation in θ away from π is compensated by the dipolar interactions (Fig. 3d). We obtain a theoretical
phase boundary by numerically averaging the self-consistent solution
over both disordered spin positions and local fields. The resultant
phase boundary is in reasonable agreement with the experimental
observations for short to moderate interaction times τ1, but overestimates the boundary at large τ1 (dashed line, Fig. 3b; see Methods).
Finally, Fig. 4 demonstrates that the discrete time-translation
symmetry can be further broken down to Z3 (refs 10–12, 29), resulting
in DTC order at ν= 1/3. Here, we utilize all three spin states of the
nitrogen–vacancy centre. We begin with all of the spins polarized in
the ms = 0〉 state and evolve under the bare dipolar Hamiltonian for a
duration τ1 (see Methods). Next, we apply two resonant microwave
pulses, each of duration τ2, first on the transition m m s s = 0 1 〉→ = − 〉
and then on the transition m m s s = 0 1 〉→ = + 〉. In combination, this
sequence of operations defines a single Floquet cycle with period
T= τ1+ 2τ2. As before, we measure the polarization P(nT), which is
defined as the population difference between the ms = 0〉 and
ms = −1〉 states (Fig. 4a). When each of the applied microwaves corresponds to an ideal π pulse, this sequence realizes a cyclic transition
with Z3 symmetry (Fig. 4b), which is explicitly broken by any change
in the pulse duration. The Fourier spectra of P(nT) for various pulse
durations and for two different values of τ1 are shown in Fig. 4c. With
0
0.3
0.6
0.9
Crystalline fraction, f
W1 = 275 ns
W1 = 92 ns
0.8 0.9 1 1.1 1.2
0
200
400
600
800
Interaction time, W1 (ns)
0
0.4
0.8
f
a
b
x y
z d
Q (1/T)
0.4
0.5
0.6
T(π)
0.95 1 1.05
0
60
120
Q (1/T)
0.4
0.5
0.6
0.95 1 1.05
0
60
120
c
Rotation angle, T(π)
Fourier transform
intensity, |S(Q)|2
Figure 3 | Phase diagram and transition. a, b, Crystalline fraction f (a)
and its associated phase diagram (b) as a function of θ and τ1 obtained
from a Fourier transform at late times (50<n≤100). The red diamonds
mark the phenomenological phase boundary, identified as a 10%
crystalline fraction; horizontal error bars denote the statistical error (s.d.)
from a super-Gaussian fit. In a, vertical error bars of data points (circles)
are limited by the noise floor (see Methods) and horizontal error bars
indicate the pulse uncertainty of 1%. Grey lines denote the fit to extract the
phase boundary (see Methods). In b, the colours of the data points (circles)
represent the extracted crystalline fraction at the associated parameter set.
The dashed line corresponds to a disorder-averaged theoretical prediction
for the phase boundary. Asymmetry in the boundary arises from an
asymmetric distribution of rotation angles (see Methods). c, Evolution of
the Fourier spectra as a function of θ for two different interaction times:
τ1=385 ns (top) and τ1=92 ns (bottom). d, Bloch sphere indicating a
single spin trajectory of the 2T-periodic evolution under the long-range
dipolar Hamiltonian (red) and global rotation (blue).
© 2017 Macmillan Publishers Limited, part of Springer Nature. All rights reserved.
Discrete time
crystalline order
(c)
(b) (d)
Effective interaction time
FIG. 4 (a) Signatures of time crystalline order were observed in a one dimensional chain of Ytterbium ions. In this system,
the effective spin degree of freedom is encoded in two hyperfine “clock” states of a 171Yb+ ion. (b) By varying the interaction
strength (x-axis), which is effectively parameterized by an interaction time-scale, and the strength of the perturbation on the
π-pulse (y-axis), (Zhang et al., 2017) were able to observe the system’s behavior change from a discrete time crystal phase to
a time-translation symmetry unbroken phase. Figure adapted from Fig. 3(b) of (Zhang et al., 2017). (c) (Choi et al., 2017a)
utilized a diamond sample containing a high density of Nitrogen-Vacancy color centers (∼ 15 ppm) (Choi et al., 2020). In this
system, the spin consists of two ms-sublevels and NV centers interact with one another via magnetic dipole-dipole interactions.
The interplay between the long-ranged dipolar interaction and the three dimensional nature of the sample is conjectured to
lead to critically slow thermalization (Ho et al., 2017; Kucsko et al., 2018), during which discrete time crystalline order can be
observed. (d) Experimentally measured phase boundary (red dashed line added as a guide) of the critical discrete time crystal
as a function of the effective interaction strength and the π-pulse imperfection. Figure adapted from Fig. 3(b) of (Choi et al.,
2017a).
of freedom of a system. Locally-injected energy cannot spread throughout the system (Abanin et al., 2019;
Abanin and Papi´c, 2017; Nandkishore and Huse, 2015).
MBL was originally formulated as a property of highlydisordered time-independent Hamiltonians Hˆ in which
local observables fail to relax to their thermal average
with respect to e
−βHˆ
and, instead, the long-time behavior depends on the details of the initial state, a clear
example of ergodicity breaking. It was subsequently realized that MBL can also occur in 1D periodically-driven
systems with strong disorder for appropriate driving parameters (Abanin et al., 2016; Lazarides et al., 2015;
Ponte et al., 2015). In such Floquet-MBL systems, energy absorbed during one part of the drive cycle must
be returned before its completion (Bordia et al., 2017;
D’Alessio and Polkovnikov, 2013; Ponte et al., 2015).
Consequently, the energy spreading and thermalization
necessary for drive-induced Floquet heating cannot occur (Sec. III.C).
In the meantime, interest in Floquet systems had been
re-energized by seminal work demonstrating that periodic driving can induce topological properties in an
otherwise nominally trivial system (Inoue and Tanaka,
2010; Jiang et al., 2011; von Keyserlingk and Sondhi,
2016a,b; Lindner et al., 2011; Potirniche et al., 2017;
Potter et al., 2016; Roy and Harper, 2016, 2017;
Thakurathi et al., 2013; Wang et al., 2013). In particular, (Jiang et al., 2011) and (Thakurathi et al.,
2013) considered periodically-driven versions of a Majorana chain in which the time-dependent Hamiltonian toggles between topological superconducting and
trivial insulating states. These free fermion models avoid Floquet heating by virtue of their integrability, which does not survive generic perturbations involving interactions. For such drives, the Floquet operator takes on a particularly simple form,
UF = exph
icP
j
iγA
j
γ
B
j
i
exph
iJ P
j
iγB
j
γ
B
j+1i
(Prosen,
1998; Thakurathi et al., 2013). For c near π/2, there
are “Floquet Majorana fermions” at quasienergy π. In
other words, there are locally-indistinguishable states of
even/odd fermion parity, associated with edge modes. In
an undriven system, Majorana edge modes would be degenerate (i.e. they would be zero modes), but the periodic driving splits their Floquet eigenvalues by π.
This property of the spectrum does not imply subharmonic response of the system for generic initial conditions
(and, moreover, it is not stable to interactions). However,
a Jordan-Wigner transformation of the driven Majorana
chain yields a driven Ising model that exhibits subharmonic oscillations of the Ising order parameter; moreover,
by adding strong disorder leading to MBL, the system
could be stabilized against interactions (Khemani et al.,
2016). Initially it was not believed that the subharmonic
response of the resulting “π spin glass” could survive in
the absence of the Ising symmetry, implying that, in analogy to the discussions of the XY magnet in Sec. II.A, a
13
time crystal stable against generic perturbations did not
exist (Khemani et al., 2016).
This sentiment was overturned in (Else et al., 2016),
which showed that discrete time crystals are a stable
phase of matter in Floquet-MBL systems with only time
translation symmetry. In particular, a discrete time crystal in a closed system must satisfy Eq. 3 in the absence
of a bath and in a manner that is stable against arbitrary
weak perturbations respecting time translation symmetry. Other symmetries may or may not be present, but
Eq. 3 should hold even when those symmetries are violated. These developments led rapidly to the first phase
diagram for a time crystal and to proposals describing
how to create and measure discrete time crystals in experiments (Yao et al., 2017), culminating in the first observations of time-crystalline behavior (Fig. 4) (Choi et al.,
2017a; Zhang et al., 2017).
Thus far, the above discussions have focused on manybody localization as a possible strategy for stabilizing
discrete time crystals. One of the caveats of using MBL
is that the approach depends on the robustness of manybody localization itself. While MBL has purportedly
been proven to exist in certain undriven, one-dimensional
spin chain models with random local interactions (Imbrie,
2016), its stability in d > 1 and in long-range interacting
systems remains an open question (De Roeck and Huveneers, 2017; Khemani et al., 2021; Luitz et al., 2017;
Thiery et al., 2018; Yao et al., 2014, 2021); to date, there
is no mathematical proof for the stability of many-body
localized SτB in a Floquet system in any dimension. An
alternate strategy for stabilizing DTC order, termed Floquet prethermalization, can occur in any dimension and
in the presence of long-range interactions, so long as the
driving frequency, ωD, is sufficiently high. To this end,
in the remainder of this section focused on closed systems (Fig. 1), we will focus in subsection IV.B on MBL
discrete time crystals in 1D and in subsection IV.D on
prethermal discrete time crystals in arbitrary dimension
and with power-law interactions.
B. Many-body localized discrete time crystal
Our focus in this subsection will be on highlighting
the key features of time crystalline order in Floquet MBL
systems, by describing recent observations from three distinct experimental platforms: trapped atomic ions (Yao
et al., 2017; Zhang et al., 2017), spins in solid state
materials (Abobeih et al., 2019; Randall et al., 2021),
and superconducting qubits (Arute et al., 2019; Frey and
Rachel, 2022; Mi et al., 2021).
Before describing the experiments, we begin by introducing a standard model for a period-doubled discrete
time crystal in a spin-1/2 chain, and discuss several limits of this model. While the experiments will not implement this specific Floquet unitary, the spirit of their
Floquet dynamics will be captured by this example. In
particular, consider Floquet time evolution (with a period, T0 = t1 + t2) governed by alternating between two
time-independent Hamiltonians:
H(t) = (
H1 , for time t1
H2 , for time t2.
(13)
Let us take H1, H2 as given by:
H1 = −
X
hi,ji
Jijσ
z
i σ
z
j −
X
i
(h
z
i σ
z
i + h
y
i σ
y
i + h
x
i σ
x
i
)
H2 = g
X
i
σ
x
i
. (14)
with ~σ being Pauli spin operators and Jij , hx
i
, hy
i
, hz
i
sufficiently disordered to ensure that the spin chain is
many-body localized. The simplest way to see the (trivial) emergence of a period-doubled (i.e. ν = 1/2 subharmonic) response is to consider the decoupled limit
(Jij = 0) with only a longitudinal field, hz, along ˆz. For
any individual spin initially along the ˆz-axis, the spin will
Larmor precess around the ˆx-field during the second portion, H2, of the Floquet evolution. When timed appropriately, t2 = π/g, this evolution implements a so-called
π-pulse, which flips the spin, and causes a period-doubled
response. However, much like our discussion of the map
Φ(x) = −x in Section II, this period doubling is not
rigid to perturbations and not indicative of a many-body
phase. In particular, any imperfections in the timing of
the π-pulse will immediately lead to the breakdown of the
period-doubled response (Yao et al., 2017). However, by
turning on the Ising interactions between the spins, in
conjunction with the disorder which leads to MBL, the
system becomes robust to small imperfections and the
subharmonic response is rigid to arbitrary, weak perturbations of both the initial state and the Hamiltonian (so
long as these perturbations respect the period of the Floquet evolution). We note that this last parenthetical distinguishes time crystalline order in closed systems from
time crystalline order in open systems, where perturbations that explicitly break the discrete time translation
symmetry of the dynamics can still be allowed (see Section V.E).
C. Experimental signatures of disordered time crystals
1. Trapped ion spin chains
Zhang et al., 2017 observed and characterized time
crystalline behavior in a spin chain (Fig. 4a) composed
of trapped atomic ions. In the experiment, each ion
acts as an effective spin, and interactions are controlled
through external, optical spin-dependent forces (Monroe
et al., 2021). The system is periodically driven by successively applying three time-independent Hamiltonians,
14
corresponding to a global drive, interactions, and disorder (Smith et al., 2016). The disorder is programmed by
individually addressing each spin with a tunable laser
beam. The ion chain was composed of a relatively
small number of effective spins (between L = 10 − 14)
and the time crystalline response exhibited some sensitivity to the initial conditions (Khemani et al., 2019;
Zhang et al., 2017), suggesting that long-range interactions could be leading to a time crystalline response stabilized by prethermalization (Sec. IV.D) rather than localization. The experiment was able to observe a cross-over
between the DTC regime and the symmetry unbroken
phase (Fig. 4b). To do so, Zhang et al., 2017 measured
the Fourier spectrum of each individual spin and studied the variance of the amplitude of the ν = 1/2 subharmonic response as a function of the π-pulse imperfection,
ε. By increasing the strength of the interactions between
the ion spins, they demonstrated that the location of the
variance peak shifted toward larger values of ε, consistent with the expectation that many-body interactions
are essential for stabilizing time crystalline order.
2. Spins in condensed matter
Signatures of time crystalline order in solid-state systems have been observed in both disordered NitrogenVacancy (NV) ensembles (Choi et al., 2017a; Ho et al.,
2017) and NMR systems (Luitz et al., 2020; Pal et al.,
2018; Rovny et al., 2018a,b). In the context of NV centers (Fig. 4c,d), despite the presence of strong disorder,
it is known that dipolar interactions in three-dimensions
cannot lead to localization; however, the resulting timecrystalline order can exhibit an anomalously long lifetime owing to critically slow thermalization (Ho et al.,
2017). One of the puzzles arising from NMR experiments
on phosphorus nuclear spins in ammonium dihydrogen
phosphate was the observation of period doubling despite the lack of disorder and a high temperature initial
state; these observations were ultimately understood as
consequences of an approximate long-lived U(1) conservation law (Luitz et al., 2020), which leads to effective
prethermal time crystalline order (see Sec. IV.D).
Recent work in the solid-state has focused on pushing
toward a realization of time crystalline order in a regime
compatible with many-body localization (Randall et al.,
2021). As depicted in Fig. 5(a), Randall et al., 2021 utilize a platform consisting of a precisely characterized array of 27 nuclear spins surrounding a single NV center in
diamond (Abobeih et al., 2019). Owing to differences in
the hyperfine interaction strengths, each nuclear spin is
individually addressable (for both initialization and read
out [Fig. 5(b)]). In order to work with an effective onedimensional geometry (thus avoiding issues regarding the
stability of MBL in d > 1), (Randall et al., 2021) select a
specific 9-spin subset of the 27 nuclear spins. By preparing a variety of product initial states, (Randall et al.,
2021) demonstrates that dipolar interactions between the
nuclear spins lead to robust period doubling for nearly
∼ 103 Floquet cycles (note that each Floquet cycle lasts
10 ms), independent of the initial state [Fig. 5(c)]. Moreover, they show that local thermalization occurs within
∼ 10 Floquet cycles, demonstrating that the observed
time crystalline order is not a result of slow thermalization.
3. Superconducting transmon qubits
Signatures of time crystalline order have also recently been observed in three experiments utilizing superconducting transmon qubits (Frey and Rachel, 2022;
Mi et al., 2021; Xu et al., 2021). Working with
Google’s ‘Sycamore’ processor, (Mi et al., 2021) employ a
quantum-circuit-based approach to demonstrating MBL
time crystalline order (Ippoliti et al., 2020). In particular, in order to work with a one dimensional system, (Mi et al., 2021) isolate a nearest-neighbor coupled chain of L = 20 qubits from the two-dimensional
array (Fig. 5d); an analogous strategy is taken by (Frey
and Rachel, 2022), who isolate an L = 57 qubit chain
on IBM’s quantum processors: ibmq manhattan and
ibmq brooklyn. Both (Mi et al., 2021) and (Frey and
Rachel, 2022) utilize one and two-qubit gates in order
to implement a digital Floquet sequence. For the experiment performed on the Sycamore processor, the specific
Floquet sequence was given by (Fig. 5e),
UF = e
− i
2
P
i hiσ
z
i e
− i
4
P
i
Jiσ
z
i σ
z
i+1 e
− i
2
πg P
i σ
x
i
, (15)
consisting of random longitudinal fields, disordered
nearest-neighbor Ising interactions, and approximate πpulses. Deviations from the ideal π-pulse limit (i.e. g = 1
in Eq. 15) are used to control the transition between
the discrete time crystal phase (i.e. g = 0.97 in Fig. 5f)
and the trivial thermal phase (i.e. g = 0.6 in Fig. 5f).
To demonstrate that the observed subharmonic response
is not affected by the choice of initial states, both (Mi
et al., 2021) and (Frey and Rachel, 2022) probe the Floquet dynamics starting from random initial bit-strings.
In addition, (Mi et al., 2021) also experimentally implement a finite-size-scaling analysis by varying the length of
their one dimensional chain between contiguous subsets
of 8, 12, and 16 transmon qubits; this reveals a transition between the MBL discrete time crystal and the
thermal phase at a critical value of the π-pulse imperfections, 0.83 & gc . 0.88. Finally, in order to characterize
the intrinsic gate errors and decoherence of their system (with T1, T2 ∼ 100µs (Arute et al., 2019; Kjaergaard
et al., 2020)), (Mi et al., 2021) implement a benchmarking “echo” Floquet sequence, which reverses the digital
time evolution after a set number of Floquet cycles. Dividing by this benchmarking sequence leads to signatures
15
Figure 1: Programmable spin-based quantum simulator. (A) We program an effective 1D
chain of 9 spins in an interacting cluster of 27 13C nuclear spins (orange) close to a single NV
center. Connections indicate nuclear-nuclear couplings |Jjk| > 1.5 Hz, and blue (red) lines
represent negative (positive) nearest-neighbor couplings within the chain (24). Magnetic field:
Bz ⇠ 403 G. (B) Experimental sequence: The spins are initialized by applying the PulsePol
sequence (29), followed by rotations of the form R(#, ') = exp⇥
i#
2 (sin(')x + cos(')y)
⇤
.
After evolution under the Floquet sequence UF = [Uint(⌧ ) · Ux(✓) · Uint(⌧ )]N , the spins are
sequentially read out through the NV electronic spin using electron-nuclear and nuclear-nuclear
two-qubit gates (see text). Colored boxes with ‘I’ denote re-initialization into the given state.
(C) Coupling matrix for the 9-spin chain. (D) Average coupling magnitude as a function of site
distance across the chain. Orange line: least-squares fit to a power-law function J0/|j  k|
↵,
giving J0 = 6.7(1) Hz and ↵ = 2.5(1). (E) Measured expectation values hz
j i after initializing
the state |"""""""""i. The data is corrected for measurement errors (25).
12
Figure 1: Programmable spin-based quantum simulator. (A) We program an effective 1D
chain of 9 spins in an interacting cluster of 27 13C nuclear spins (orange) close to a single NV
center. Connections indicate nuclear-nuclear couplings |Jjk| > 1.5 Hz, and blue (red) lines
represent negative (positive) nearest-neighbor couplings within the chain (24). Magnetic field:
Bz ⇠ 403 G. (B) Experimental sequence: The spins are initialized by applying the PulsePol
sequence (29), followed by rotations of the form R(#, ') = exp⇥
i#
2 (sin(')x + cos(')y)
⇤
.
After evolution under the Floquet sequence UF = [Uint(⌧ ) · Ux(✓) · Uint(⌧ )]N , the spins are
sequentially read out through the NV electronic spin using electron-nuclear and nuclear-nuclear
two-qubit gates (see text). Colored boxes with ‘I’ denote re-initialization into the given state.
(C) Coupling matrix for the 9-spin chain. (D) Average coupling magnitude as a function of site
distance across the chain. Orange line: least-squares fit to a power-law function J0/|j  k|
↵,
giving J0 = 6.7(1) Hz and ↵ = 2.5(1). (E) Measured expectation values hz
j i after initializing
the state |"""""""""i. The data is corrected for measurement errors (25).
12
Figure 4: Observation of the DTC response for generic initial states. (A) Individual spin expectation values hz
j i as a function of N after initializing the spins in the Neel state ´ |"#"#"#"#"and applying UF for ✓ = 0.95⇡ and ⌧ = 5 ms. (B) Averaged two-point correlation function corresponding to the data in (A). The DTC response persists to similar high N as for the polarized state (Fig. 3B). (C) Fourier transform of the data in (B), showing the period-doubled
response. (D) Average correlation for even (upper curve) and odd (lower curve) N for 9 randomly chosen initial states, plus the polarized state and the Neel state (indicated in (E)) with ´
✓ = 0.95⇡ and ⌧ = 5 ms. Each data point is the average over even/odd integers in the range
N to N + 10. Three of the states are measured up to N = 800, the others to N = 300. The
dashed black line is a fit of ||, averaged over the three states measured to N = 800, using a
phenomenological function f(N) = AeN/N1/e , giving A = 0.76(1) and N1/e = 472(17). (ECalculated energy density E for all possible states of the form NL
j |mj i, mj 2 {", #} (black
lines). The initial states measured in (D) are indicated by the corresponding colors.
15
Figure 4: Observation of the DTC response for generic initial states. (A) Individual spin expectation values hz
j i as a function of N after initializing the spins in the Neel state ´ |"#"#"#"#"i
and applying UF for ✓ = 0.95⇡ and ⌧ = 5 ms. (B) Averaged two-point correlation function ,
corresponding to the data in (A). The DTC response persists to similar high N as for the polarized state (Fig. 3B). (C) Fourier transform of the data in (B), showing the period-doubled
response. (D) Average correlation for even (upper curve) and odd (lower curve) N for 9 randomly chosen initial states, plus the polarized state and the Neel state (indicated in (E)) with ´
✓ = 0.95⇡ and ⌧ = 5 ms. Each data point is the average over even/odd integers in the range
N to N + 10. Three of the states are measured up to N = 800, the others to N = 300. The
dashed black line is a fit of ||, averaged over the three states measured to N = 800, using a
phenomenological function f(N) = AeN/N1/e , giving A = 0.76(1) and N1/e = 472(17). (E)
Calculated energy density E for all possible states of the form NL
j |mj i, mj 2 {", #} (black
lines). The initial states measured in (D) are indicated by the corresponding colors.
15
(a) (b)
quasienergy
TOBER 2019
s that can be executed simultaneously
rray. We calibrated and benchmarked
nent and system level using a powerful
arking11. Finally, we used componentdict the performance of the whole sysum information behaves as expected
 task
macy, we compare our quantum procesical computers in the task of sampling
quantum circuit11,13,14. Random circuits
marking because they do not possess
r limited guarantees of computational
uits to entangle a set of quantum bits
n of single-qubit and two-qubit logiantum circuit’s output produces a set
0101, 1011100, …}. Owing to quantum
tribution of the bitstrings resembles
oduced by light interference in laser
gs are much more likely to occur than
his probability distribution becomes
e number of qubits (width) and number
rocessor is working properly using a
nchmarking11,12,14, which compares how
experimentally with its corresponding
imulation on a classical computer. For
asured bitstrings {xi
} and compute the
ng fidelity11,13,14 (see alsoSupplementary
n of the simulated probabilities of the
"P x( )# − 1 (1) n i i
, P(xi
) is the probability of bitstring xi
m circuit, and the average is over the
, FXEB is correlated with how often we
ngs. When there are no errors in the
on of probabilities is exponential (see
nd sampling from thisdistribution will
r hand, sampling from the uniform
2n
 and produce FXEB = 0. Values of FXEB
e probability that no error has occurred
obabilities P(xi
) must be obtained from
um circuit, and thus computing FXEB is
tum supremacy. However, with certain
btain quantitative fidelity estimates of
ing wide and deep quantum circuits.
nough FXEB for a circuit with sufficient
assical computing cost is prohibitively
use our logic gates are imperfect and
 create are sensitive to errors. A single
f the algorithm will completely shuffle
n close to zero fidelity11 (see also Supore, in order to claim quantum supremsor that executes the program with
ocessor
sor named ‘Sycamore’ which consists
 transmon qubits, where each qubit is
eighbours, in a rectangular lattice. The
connectivity was chosen to be forward-compatible with error correction using the surface code26. A key systems engineering advance of this
device is achieving high-fidelity single- and two-qubit operations, not
just in isolation but also while performing a realistic computation with
simultaneous gate operations on many qubits. We discuss the highlights
below; see also the Supplementary Information.
In a superconducting circuit, conduction electrons condense into a
macroscopic quantum state, such that currents and voltages behave
quantum mechanically2,30. Our processor uses transmon qubits6
, which
can be thought of as nonlinear superconducting resonators at 5–7GHz.
The qubit is encoded as the two lowest quantum eigenstates of the
resonant circuit. Each transmon has two controls: a microwave drive
to excite the qubit, and a magnetic flux control to tune the frequency.
Each qubit is connected to a linear resonator used to read out the qubit
state5
. As shown in Fig. 1, each qubit is also connected to its neighbouring
qubits using a new adjustable coupler31,32. Our coupler design allows us
to quickly tune the qubit–qubit coupling from completely off to 40MHz.
One qubit did not function properly, so the device uses 53 qubits and
86 couplers.
The processor is fabricated using aluminium for metallization and
Josephson junctions, and indium for bump-bonds between two silicon
wafers. The chip is wire-bonded to a superconducting circuit board
and cooled to below 20mK in a dilution refrigerator to reduce ambient
thermal energy to well below the qubit energy. The processor is connected through filters and attenuators to room-temperature electronics,
Qubit Adjustable coupler
a
b
10 mm
Fig. 1 | The Sycamore processor. a, Layout of processor, showing a rectangular
array of 54 qubits (grey), each connected to its four nearest neighbours with
couplers (blue). The inoperable qubit is outlined. b, Photograph of the
Sycamore chip.
2
a c
1.0
0.5
0.0
-0.5
-1.0
Aഥ (𝑈෡୊
୲
)
Aഥ0 (𝑈෡ECHO)
b
Aഥ (𝑈෡୊
୲
)
Aഥ0 (𝑈෡ECHO)
Disorder and Initial-State Averaged Autocorrelators
෡
=(0)
෡
=(W)
Q1:
Q2:
Q3:
Q4:
Q5:
Q20:
0 10 20
t t
𝑈෡F (ut Cycles)
=෡(W)
Xg
Xg
ZZ (I12)
Xg
Xg
ZZ (I34)
ZZ (I23)
Xg
ZZ (I45)
Xg
Z (h1)
Z (h2)
Z (h3)
Z (h4)
Z (h5)
Z (h20)
Random Bit-strings
d
20
15
10
5
Qubit
ഥ
A/ഥ
A0
Aഥ/Aഥ0
1.0
0.0
-1.0
0.5
-0.5
t t
෡
=(W)
0 10 20 0 20 40 60 80 100
t t
0 10 20 0 20 40 60 80 100
Random Ii and hi
g = 0.60, Qubit 11 g = 0.97, Qubit 11
0
1
0
1
1
0
1
0
0
0
1
0
0
1
1
0
0
1
Instance 1
Instance 2
Instance 3
Instance 4
Instance 5
1.0
0.0
-1.0
0.5
-0.5
g = 0.60,
Qubit 11
g = 0.97,
Qubit 11
Thermal MBL-DTC
𝑈෡୊
୲ (𝑈෡୊
†)t
𝑈෡ECHO
-1.0
-0.5
0.0
0.5
1.0
0 20 40 60 80 100
Thermal (g = 0.60) MBL-DTC (g = 0.97)
FIG. 2. Observing a many-body localized discrete time-crystal. a, Schematic of the experimental circuit composed
of t identical cycles of the unitary UˆF. The local polarization of each qubit, hZˆ(t)i, is measured at the end. In the following
panels, we investigate a number of disorder instances each with a di↵erent random bit-string initial state. b, Experimental
values of hZˆ(t)i measured at qubit 11. Data are shown for five representative circuit instances deep in the thermal (g = 0.60)
and MBL-DTC (g = 0.97) phases. c, Autocorrelator A = hZˆ(0)Zˆ(t)i at qubit 11, obtained from averaging the results of 36
circuit instances. For the same circuit instances, the average autocorrelator at the output of UˆECHO = (Uˆ †
F)
t
Uˆt
F is also measured
and its square root, A0, is shown alongside A for comparison. d, Top panels: The ratio A/A0 obtained from panel c. Bottom
panels: A/A0 as a function of t and qubit location.
are varied in order to demonstrate stability of the phase
in an extended parameter region and across disorder realizations; The limitations of (ii) finite size and (iii) finite
coherence time are addressed, respectively, by varying
the number of qubits in the system and by separating
e↵ects of extrinsic decoherence from intrinsic thermalization; (iv) The existence of eigenstate order across the entire spectrum is established. The flexibility of our quantum processor, combined with the scalable experimental
protocols devised in the following, allows us to fulfill these
criteria and observe time-crystalline eigenstate order.
The experiment is conducted on an open-ended, linear
chain of L = 20 superconducting transmon qubits (Q1
through Q20) that are isolated from a two-dimensional
grid. We drive the qubits via a time-periodic (Floquet)
circuit Uˆt
F with t identical cycles (Fig. 2a) of UˆF:
UˆF = e i
2
P
i hiZˆi
| {z }
longitudinal fields
e i
4
P
i iZˆiZˆi+1
| {z }
Ising interaction
e i
2 ⇡g P
i Xˆi
| {z }
x rotation by ⇡g
(1)
where Xˆi and Zˆi are Pauli operators. Each i (hi) is
sampled randomly from [1.5⇡, 0.5⇡] ([⇡, ⇡]) for every realization of the circuit. Overall, UˆF implements an
interacting Ising model that is periodically “kicked” by a
transverse pulse that rotates all qubits by ⇡g about the x
axis. In this work, g is tuned within the range [0.5, 1.0] to
explore the DTC phase and its transition into a thermal
phase. At g = 1, the model implements a ⇡ pulse which
exactly flips all qubits (in the z basis) and returns them
to the initial state over two periods. A key signature of
the DTC is the presence of robust period doubling, i.e.
extending over a finite extent in parameter space, even
as g is tuned away from 1. Strong Ising interactions,
which produce long-range spatial order, are essential for
this robustness7,10. This is in contrast to a system of
decoupled qubits ( = 0) which rotate by a continuously
varying angle ⇡g every period instead of being locked
at period doubling. Prior theoretical work32 has shown
that model (1) is expected to be in an MBL DTC phase
in the range g>gc, and transition to a thermal phase at
a critical value gc ⇡ 0.84.
Achieving MBL in this model for g ⇠ 1 requires disorder in the two-qubit interaction, i, which is even under
Ising symmetry12,32,
Q
i Xˆi, a condition that was not met
by some past DTC experiments26,27. Ising-odd terms,
i.e. hi, are approximately dynamically decoupled by the
x pulses over two periods, thereby lowering their e↵ective
disorder strength and hindering localization (in the absence of independent disorder in the i). Utilizing newly
developed CPHASE gates (see SM for details) with continuously tunable conditional phases allows us to engineer strong disorder in i to fulfill this key requirement.
2
a c
1.0
0.5
0.0
-0.5
-1.0
Aഥ (𝑈෡୊
୲
)
Aഥ0 (𝑈෡ECHO)
b
Aഥ (𝑈෡୊
୲
)
Aഥ0 (𝑈෡ECHO)
Disorder and Initial-State Averaged Autocorrelators
෡
=(0)
෡
=(W)
Q1:
Q2:
Q3:
Q4:
Q5:
Q20:
0 10 20
t t
𝑈෡F (ut Cycles)
=෡(W)
Xg
Xg
ZZ (I12)
Xg
Xg
ZZ (I34)
ZZ (I23)
Xg
ZZ (I45)
Xg
Z (h1)
Z (h2)
Z (h3)
Z (h4)
Z (h5)
Z (h20)
Random Bit-strings
d
20
15
10
5
Qubit
ഥ
A/ഥ
A0
Aഥ/Aഥ0
1.0
0.0
-1.0
0.5
-0.5
t t
෡
=(W)
0 10 20 0 20 40 60 80 100
t t
0 10 20 0 20 40 60 80 100
Random Ii and hi
g = 0.60, Qubit 11 g = 0.97, Qubit 11
0
1
0
1
1
0
1
0
0
0
1
0
0
1
1
0
0
1
Instance 1
Instance 2
Instance 3
Instance 4
Instance 5
1.0
0.0
-1.0
0.5
-0.5
g = 0.60,
Qubit 11
g = 0.97,
Qubit 11
Thermal MBL-DTC
𝑈෡୊
୲ (𝑈෡୊
†)t
𝑈෡ECHO
-1.0
-0.5
0.0
0.5
1.0
0 20 40 60 80 100
Thermal (g = 0.60) MBL-DTC (g = 0.97)
FIG. 2. Observing a many-body localized discrete time-crystal. a, Schematic of the experimental circuit composed
of t identical cycles of the unitary UˆF. The local polarization of each qubit, hZˆ(t)i, is measured at the end. In the following
panels, we investigate a number of disorder instances each with a di↵erent random bit-string initial state. b, Experimental
values of hZˆ(t)i measured at qubit 11. Data are shown for five representative circuit instances deep in the thermal (g = 0.60)
and MBL-DTC (g = 0.97) phases. c, Autocorrelator A = hZˆ(0)Zˆ(t)i at qubit 11, obtained from averaging the results of 36
circuit instances. For the same circuit instances, the average autocorrelator at the output of UˆECHO = (Uˆ †
F)
t
Uˆt
F is also measured
and its square root, A0, is shown alongside A for comparison. d, Top panels: The ratio A/A0 obtained from panel c. Bottom
panels: A/A0 as a function of t and qubit location.
are varied in order to demonstrate stability of the phase
in an extended parameter region and across disorder realizations; The limitations of (ii) finite size and (iii) finite
coherence time are addressed, respectively, by varying
the number of qubits in the system and by separating
e↵ects of extrinsic decoherence from intrinsic thermalization; (iv) The existence of eigenstate order across the entire spectrum is established. The flexibility of our quantum processor, combined with the scalable experimental
protocols devised in the following, allows us to fulfill these
criteria and observe time-crystalline eigenstate order.
The experiment is conducted on an open-ended, linear
chain of L = 20 superconducting transmon qubits (Q1
through Q20) that are isolated from a two-dimensional
grid. We drive the qubits via a time-periodic (Floquet)
circuit Uˆt
F with t identical cycles (Fig. 2a) of UˆF:
UˆF = e i
2
P
i hiZˆi
| {z }
longitudinal fields
e i
4
P
i iZˆiZˆi+1
| {z }
Ising interaction
e i
2 ⇡g P
i Xˆi
| {z }
x rotation by ⇡g
(1)
where Xˆi and Zˆi are Pauli operators. Each i (hi) is
sampled randomly from [1.5⇡, 0.5⇡] ([⇡, ⇡]) for every realization of the circuit. Overall, UˆF implements an
interacting Ising model that is periodically “kicked” by a
transverse pulse that rotates all qubits by ⇡g about the x
axis. In this work, g is tuned within the range [0.5, 1.0] to
explore the DTC phase and its transition into a thermal
phase. At g = 1, the model implements a ⇡ pulse which
exactly flips all qubits (in the z basis) and returns them
to the initial state over two periods. A key signature of
the DTC is the presence of robust period doubling, i.e.
extending over a finite extent in parameter space, even
as g is tuned away from 1. Strong Ising interactions,
which produce long-range spatial order, are essential for
this robustness7,10. This is in contrast to a system of
decoupled qubits ( = 0) which rotate by a continuously
varying angle ⇡g every period instead of being locked
at period doubling. Prior theoretical work32 has shown
that model (1) is expected to be in an MBL DTC phase
in the range g>gc, and transition to a thermal phase at
a critical value gc ⇡ 0.84.
Achieving MBL in this model for g ⇠ 1 requires disorder in the two-qubit interaction, i, which is even under
Ising symmetry12,32,
Q
i Xˆi, a condition that was not met
by some past DTC experiments26,27. Ising-odd terms,
i.e. hi, are approximately dynamically decoupled by the
x pulses over two periods, thereby lowering their e↵ective
disorder strength and hindering localization (in the absence of independent disorder in the i). Utilizing newly
developed CPHASE gates (see SM for details) with continuously tunable conditional phases allows us to engineer strong disorder in i to fulfill this key requirement.
Floquet cycle, N Floquet cycle, N
(c)
(d) (e) (f)
Floquet cycle, N
FIG. 5 (a) Schematic image depicting the 9 spin subset of the 27 pre-characterized nuclear spins surrounding the single NV
center. (b) Each nuclear spin can be individually initialized and read-out via coupling to the NV center. The Floquet sequence
consists of Uint, which includes a disordered long-ranged Ising interaction and a disordered longitudinal field followed by an
approximate π-pulse, Rx(θ). The disorder is naturally inherited from the random positioning of the nuclear spins within the
diamond lattice. (c) In the MBL discrete time crystal phase, the system exhibits robust subharmonic oscillations lasting ∼ 103
Floquet cycles. The different colors are associated with different initial states, which are characterized by their quasienergy
in the right panel. Crucially, the time crystalline behavior is independent of the initial state, as expected for an MBL time
crystal. (d) Schematic depicting the 53 transmon qubit Sycamore chip. (Mi et al., 2021) isolate one dimensional chains of
L = 8, 12, 16, 20 qubits from this two-dimensional grid. (e) A digital Floquet sequence consisting of random longitudinal fields,
disordered nearest-neighbor Ising interactions, and approximate π-pulses are applied to random “bit-string” initial states. (f)
In the thermal phase (left panel), the disorder averaged autocorrelation function quickly decays to zero. In the MBL time
crystal phase, the same correlation function exhibits subharmonic oscillations lasting ∼ 102 Floquet cycles. (Mi et al., 2021)
also implement a benchmarking “echo” sequence, Uecho, which demonstrates that the time crystal’s lifetime is consistent with
being limited by experimental imperfections and decoherence. Figures a-c are adapted from (Randall et al., 2021), while figures
d-f are adapted from (Arute et al., 2019) and (Mi et al., 2021).
of time crystalline order that exhibit minimal effective
decay.
D. Prethermal discrete time crystal
1. Floquet prethermalization
While many-body localization provides a quantum approach to realizing a time crystal with an infinite lifetime
in the thermodynamic limit, τ ∼ e
L → ∞, in this section,
we focus on an alternate, disorder-free strategy, dubbed
Floquet prethermalization (Fig. 1). Here, the lifetime of
the time crystalline order does not scale with the system
size, but can be exponentially long in a particular control
parameter, namely, the ratio of the driving frequency to
local energy scales, J, within the system: τ ∼ e
ωD/J
.
In static systems, the concept of prethermalization is
a powerful framework for understanding the thermalization of systems with disparate energy scales—the dynamics (and thus thermalization) of “fast moving” degrees of freedom are governed by an effective Hamiltonian where the slow degrees of freedom remain basically
frozen (Berges et al., 2004; Gring et al., 2012; Kagan and
symmetry generated by X. This Ising symmetry corresponds to an approximate emergent symmetry UXU† of Uf
(the term emergent is used for the reason stated above, and
approximate because it is an exact symmetry of U~ f, not Uf,
and therefore is approximately conserved for times t ≪ t!).
Suppose that D spontaneously breaks the symmetry X
below some finite critical temperature τc. For example,
working in two dimensions or higher, we could have
D ¼ −J
Phi;jiσz
i σz
j plus additional smaller terms of strength
which break integrability. We are interested in the regime
where the heating time t! ≫ tpre−thermal, where tpre−thermal is
the thermalization time of D.
Now, consider the time evolution jψðtÞi, starting from a
given short-range correlated state jψð0Þi. We also define
the rotated states jψ~ðtÞi ¼ UjψðtÞi. At stroboscopic times
t ¼ nT, we find that jψ~ðnTÞi ¼ ðXe−iDTÞnjψ~ð0Þi. Since
ðXe−iDTÞ2 ¼ e−2iDT, we see that at even multiples of
the period, t ¼ 2nT, the time evolution of jψ~ðtÞi is
described by the time-independent Hamiltonian D. Thus,
we expect that, after the time tpre−thermal, the system appears
to be in a thermal state of D at temperature τ. Thus,
jψ~ð2nTÞihψ~ð2nTÞj ≈ ρ~, where ρ~ is a thermal density matrix
for D at some temperature τ, and the approximate equality
means that the expectation values of local observables are
approximately the same. Note that for τ < τc, the Ising
symmetry of D is spontaneously broken and ρ~ must either
select a nonzero value for the order parameter M2n
¼ hσz
iiρ~
or have long-range correlations. The latter case is impossible given our initial state, as long-range correlations
cannot be generated in finite time. Then, at odd times
t ¼ ð2n þ 1ÞT, we have
jψ~ (ð2n þ 1ÞT)ihψ~ (ð2n þ 1ÞT)j ≈ ðXe−iDTÞρ~ðeiDTXÞ
ð18Þ
¼ Xρ~X ð19Þ
(since ρ~ commutes with D). Therefore, at odd times, the
order parameter
M2nþ1 ¼ hσz
iiXρ~X ¼ −M2n: ð20Þ
Thus, the state of the system at odd times is different from
the state at even times, and time translation by T is
spontaneously broken to time translation by 2T.
The above analysis took place in the frame rotated
by U. However, we can also consider the expectation
values of operators in the original frame, for example,
hψðtÞjσz
i jψðtÞi ¼ hψ~ðtÞjU†σz
iUjψ~ðtÞi. The rotation U is
close to the identity in the regime where the heating time
is large, so σz
i has large overlap with U†σz
iU and therefore
will display fractional frequency oscillations. [Specifically,
it follows from the construction of U that U ¼ 1 þ OðλTÞ,
and λT ≪ 1 is the regime where the heating time is large.]
We recall that the conditions for fractional frequency
oscillations in the prethermalized regime are that (a) D
must spontaneously break the Ising symmetry X up to a
finite critical temperature τc, and (b) the energy density
with respect to D of Ujψð0Þi must correspond to a
temperature τ < τc. In Fig. 1, we show the expected
behavior at low temperatures τ and contrast it with the
expected behavior in a system which is not a time crystal in
the prethermal regime.
B. Example: Periodically driven Ising spins
Let us now consider a concrete model that realizes the
behavior described above. We consider an Ising ferromagnet, with a longitudinal field applied to break the Ising
symmetry explicitly, and driven at high frequency by a very
strong transverse field. Thus, we take
HðtÞ¼ H0ðtÞþ V; ð21Þ
Short
Time
Prethermal Long
Time
(a) Time crystal
Short
Time
Prethermal Long
Time
(b) Non-time crystal
FIG. 1. The expected time dependence of hσz
ii at stroboscopic times, starting from a low-temperature state with respect to UDU† (for
example, for a state with all spins polarized in the z direction.). Panel (a) shows the prethermal time-crystal phase, and panel (b) shows
the non-time-crystal prethermal phase.
PRE-THERMAL PHASES OF MATTER PROTECTED BY … PHYS. REV. X 7, 011026 (2017)
011026-5
symmetry generated by X. This Ising symmetry corresponds to an approximate emergent symmetry UXU† of Uf
(the term emergent is used for the reason stated above, and
approximate because it is an exact symmetry of U~ f, not Uf,
and therefore is approximately conserved for times t ≪ t!).
Suppose that D spontaneously breaks the symmetry X
below some finite critical temperature τc. For example,
working in two dimensions or higher, we could have
D ¼ −J
Phi;jiσz
i σz
j plus additional smaller terms of strength
which break integrability. We are interested in the regime
where the heating time t! ≫ tpre−thermal, where tpre−thermal is
the thermalization time of D.
Now, consider the time evolution jψðtÞi, starting from a
given short-range correlated state jψð0Þi. We also define
the rotated states jψ~ðtÞi ¼ UjψðtÞi. At stroboscopic times
t ¼ nT, we find that jψ~ðnTÞi ¼ ðXe−iDTÞnjψ~ð0Þi. Since
ðXe−iDTÞ2 ¼ e−2iDT, we see that at even multiples of
the period, t ¼ 2nT, the time evolution of jψ~ðtÞi is
described by the time-independent Hamiltonian D. Thus,
we expect that, after the time tpre−thermal, the system appears
to be in a thermal state of D at temperature τ. Thus,
jψ~ð2nTÞihψ~ð2nTÞj ≈ ρ~, where ρ~ is a thermal density matrix
for D at some temperature τ, and the approximate equality
means that the expectation values of local observables are
approximately the same. Note that for τ < τc, the Ising
symmetry of D is spontaneously broken and ρ~ must either
select a nonzero value for the order parameter M2n
¼ hσz
iiρ~
or have long-range correlations. The latter case is impossible given our initial state, as long-range correlations
cannot be generated in finite time. Then, at odd times
t ¼ ð2n þ 1ÞT, we have
jψ~ (ð2n þ 1ÞT)ihψ~ (ð2n þ 1ÞT)j ≈ ðXe−iDTÞρ~ðeiDTXÞ
ð18Þ
¼ Xρ~X ð19Þ
Short
Time
Prethermal Long
Time
(a) Time crystal
FIG. 1. The expected time dependence of hσz
ii at stroboscopic timeexample, for a state with all spins polarized in the z direction.). Panelthe non-time-crystal prethermal phase.
PRE-THERMAL PHASES OF MATTER PROTECTED BY 01102log(t) log(t)
Non time crystal Time crystal order
FIG. 6 Schematic depicting prethermal time crystalline order
identified via the stroboscopic behavior of the magnetization
as a function of time. (a) In the non-time-crystal prethermal
phase, the magnetization during even and odd Floquet cycles
becomes identical after a short time (corresponding to local
thermalization). During the intermediate prethermal regime,
this magnetization may remain small, but non-zero, until it
decays to zero at the Floquet heating time-scale (long time).
(b) In the prethermal discrete time crystal phase, the magnetization oscillates throughout the prethermal regime, leading to stroboscopic curves that exhibit plateau behavior. The
prethermal time crystal ultimately melts at exponentially late
times, controlled by the frequency of the driving field. Figure
adapted from (Else et al., 2017).
16
Klinger, 1974). In driven Floquet systems, the presence
of two distinct energy scales is particularly natural, since
the frequency of the drive and the interaction energyscales within the Hamiltonian are independent. Indeed,
it has recently been established that Floquet prethermalization is a generic feature of driven systems in the
high-frequency regime (Abanin et al., 2017a,b, 2015; Else
et al., 2017; Kuwahara et al., 2016; Mori et al., 2016; Weidinger and Knap, 2017). From the perspective of heating,
as discussed in Sec. IV.A, one of the central consequences
of Floquet prethermalization is that the frequency of the
drive exponentially controls the heating time scale, t∗
(Abanin et al., 2015; Machado et al., 2019; Mori et al.,
2016). The physical intuition for this exponential scaling is as follow: at large frequencies, ωD  J (where J
is the local energy scale of the many-body system), the
system must undergo ∼ ωD/J local rearrangements in
order to absorb a single unit of energy from the drive.
This intuition holds for both quantum and classical systems, although in the remainder of this subsection, we
will focus on the quantum setting; we will return to the
classical case in the outlook (Sec. VI.B.1).
Crucially, (Kuwahara et al., 2016) and (Abanin et al.,
2017a) proved that up until the timescale, t∗ ∼ e
ωD/J
,
the system does not absorb energy from the drive and
the stroboscopic Floquet dynamics are (up to exponentially small corrections) captured by an effective static
Hamiltonian, Heff. Unlike MBL, these features of Floquet prethermalization are largely independent of disorder, dimension and the range of interactions (Fan et al.,
2020; Machado et al., 2020, 2019; Peng et al., 2021; Pizzi
et al., 2021a; Rubio-Abadal et al., 2020).
While the ability to exponentially delay the onset of
Floquet heating is crucial for realizing and stabilizing a
discrete time crystal, one additional key insight is still
needed, namely, the observation that Heff can exhibit
an emergent symmetry (which need not be present in
the original Floquet evolution) protected by the discrete
time-translation symmetry of the drive (Else et al., 2017;
Machado et al., 2020). The presence of such an emergent
symmetry in Heff allows one to sharply define phases of
matter (i.e. via symmetry-breaking) in the prethermal
regime (Fig. 6). A mathematical description of prethermal discrete time crystals in the quantum setting closely
follows the discussion of sections III.B.1 and III.B.2.
This lays the foundation for the connection to time
crystalline order—if a many-body system prethermalizes
to a state that spontaneously breaks the emergent symmetry of Heff, it will also exhibit time-crystalline order,
corresponding to a subharmonic oscillation between the
different symmetry sectors (Else et al., 2017; Machado
et al., 2020).
To recap, within the framework of Floquet prethermalization, realizing a time crystal requires a few ingredients: first, the Floquet drive must induce an emergent
symmetry in the prethermal effective Hamiltonian Heff.
Second, Heff must be able to host a symmetry-broken
phase with respect to the emergent symmetry. Note that
owing to Landau-Peierls-type arguments, this naturally
places constraints on the interaction range and dimensionality for realizing a prethermal discrete time crystal
(PDTC) (Kyprianidis et al., 2021; Machado et al., 2020;
Pizzi et al., 2021a). Finally, the initial state of the manybody system must have a sufficiently low energy density
(measured with respect to Heff), such that it equilibrates
to the spontaneously symmetry broken phase during the
prethermal regime (Fig. 6).
2. Prethermal discrete time crystal in a 1D trapped ion chain
To highlight the dynamical signatures of a prethermal
discrete time crystal, as well as the distinctions from an
MBL time crystal (Sec. IV.C.2 and Sec. IV.C.3), we turn
to a recent experiment performed on a trapped ion quantum simulator (Kyprianidis et al., 2021). As discussed in
Sec. IV.C.1, some of the first experimental observations
of time crystalline behavior (Fig. 4a,b) were originally
observed in small-scale trapped ion experiments (Zhang
et al., 2017), and one of the central advances in recent
work is the ability to experimentally distinguish between
local thermalization (e.g. “short time” in Fig. 6) and latetime dynamics in the prethermal regime.
The experiment consists of a one dimensional chain of
N = 25 Ytterbium ions and the Floquet evolution alternates between two types of dynamics. First, a global πpulse is applied and then second, the system evolves under a disorder-less, long-range, mixed-field Ising model.
At leading order in the Floquet-Magnus expansion, the
stroboscopic dynamics of the ions are captured by the
effective Hamiltonian,
Heff =
X
i,j
Jijσ
x
i σ
x
j + By
X
i
σ
y
i
, (16)
which exhibits an emergent Ising symmetry. To begin,
(Kyprianidis et al., 2021) demonstrate that independent
of the initial state of the ion chain, the system exhibits
slow, frequency-dependent heating to infinite temperature. As aforementioned, in order for the system to exhibit time crystalline order, the initial state of the ion
chain must reach a pseudo-equilibrium state (within the
prethermal regime) in which it breaks the emergent Ising
symmetry (Fig. 7). For a one dimensional system at
finite temperature, this is only possible for sufficiently
long-ranged interactions (Fisher et al., 1972; Kosterlitz,
1976; Thouless, 1969). The trapped ion system generates such long-range interactions by using a pair of Raman laser beams to couple the internal spin states to
motional modes of the ion chain (Sørensen and Mølmer,
1999).
Initializing the system with a N´eel state (top, Fig. 7a),
(Kyprianidis et al., 2021) observe that the magnetiza-
17
it is present in Heff (Eq. 2). When such emergent symmetry is present, the exact Floquet dynamics are approximately generated
by evolving under Heff for time T, followed by
the action of G. This latter part suggests that
the time-crystalline order is naturally captured
by the system’s magnetization dynamics; the
action of G changes the sign of the order
parameter sx
i
! " every period. As a result,
there are two possibilities for the prethermal
dynamics, depending on the system’s energy
density (Fig. 1B). If the prethermal state corresponds to the symmetry-respecting paramagnet, the magnetization is zero and remains
unchanged across a period. Conversely, if the
prethermal state corresponds to the symmetrybreaking ferromagnet, the magnetization is
nonzero and alternates every period. The resulting 2T-periodic, subharmonic dynamics
is the hallmark of a time crystal.
We investigate these two regimes by measuring the autocorrelation of the magnetization
M tð Þ¼ 1
N
XN
i¼1
sx
i ð Þt ! " sx
i ð Þ 0 ! " ð3Þ
Starting with a low–energy density Néel state
(Fig. 3A), we observe that M(t) quickly decays to
zero at tpre, in agreement with the expectation
that the system equilibrates to the symmetryunbroken, paramagnetic phase. This behavior
is frequency-independent, in direct contrast to
the Floquet dynamics of the energy density
(Fig. 2A). This contrast highlights an essential
point: Although t* can be extended by increasing
the driving frequency, no order survives beyond
tprewhen the systemisin the trivialFloquetphase.
The Floquet dynamics starting from the
polarized state are markedly distinct (Fig. 3B).
First, M(t) exhibits period doubling, with M >
0 for even periods and M < 0 for odd periods.
Second, the decay of this period-doubling
behavior is directly controlled by the frequency
of the drive. Third, the lifetime of the timecrystalline order mirrors the dynamics of the
energy density shown in Fig. 2B, demonstrating that Floquet heating ultimately melts the
PDTC at late times.
By considering two additional initial states,
we explore the stability of the PDTC phase as a
function of energy density. Figure 3C depicts
both the heating time and the lifetime of the
time-crystalline order. Near the bottom of
the spectrum, where no symmetry-breaking
phase exists, the decay of the magnetization is
frequency-independent and substantially faster
than the heating time scale. By contrast, near
the top of the spectrum, where a symmetrybreaking ferromagnetic phase exists, the two
time scales are consistent with one another and
thus Floquet heating limits the PDTC lifetime.
Our results are consistent with a phase boundary occurring at energy densityh i Heff =ð Þ NJ0 ≈ 2,
in agreement with independent numerical
calculations from quantum Monte Carlo (34).
In this work, we report the experimentaobservation of robust prethermal time-crystallinbehavior that persists beyond any early-timtransient dynamics. Our results highlight thpotential of periodic driving, in general, and
prethermalization, in particular, as a frameworkfor realizing and studying out-of-equilibrium
phenomena. Even in the presence of noise, wfind that the prethermal dynamics remain
stable, which suggests that an external bath
at sufficiently low temperature can stabilize thprethermal dynamics for infinitely long time(29). This stands in contrast to localizationbased approaches for stabilizing Floquet phasesin which the presence of an external bath tendto destabilize the dynamics. Our work pointto a number of future directions: (i) exploringgeneralizations of Floquet prethermalization
to a quasi-periodic drive (36), (ii) stabilizingFloquet topological phases (37, 38), and (iiileveraging nonequilibrium many-body dynamics for enhanced metrology (39).
REFERENCES AND NOTES
1. L. D. Landau, E. M. Lifshitz, Mechanics, Third Edition: Course
of Theoretical Physics, Volume 1 (Butterworth-Heinemann,
ed. 3, 1976).
2. P. Mansfield, J. Phys. C Solid State Phys. 4, 1444–1452
(1971).
3. L. M. K. Vandersypen, I. L. Chuang, Rev. Mod. Phys. 76,
1037–1069 (2005).
4. H. Zhou et al., Phys. Rev. X 10, 031003 (2020).
5. T. Oka, S. Kitamura, Annu. Rev. Condens. Matter Phys. 10,
387–408 (2019).
6. A. C. Potter, T. Morimoto, A. Vishwanath, Phys. Rev. X 6,
041001 (2016).
Kyprianidis et al., Science 372, 1192–1196 (2021) 11 June 2021 4 of 5Fig. 3. Characterizing the PDTC phase. (A and B) (Top) Magnetization
dynamics, M(t), for the Néel state (A) and the polarized state (B). For the Néel
state, M(t) quickly decays to zero at time tpre (dashed vertical line), independent
of the drive frequency. For the polarized state, the subharmonic response (2Tperiodicity) persists well beyond tpre, and its lifetime is extended upon increasing
the drive frequency. The lifetime of the prethermal time-crystalline order tPDTC is
obtained by fitting the magnetization dynamics to an exponential decay (34).
Statistical error bars are of similar size as the point markers. (Bottom)
^x$magnetization dynamics across the entire ion chain at w/J0 = 38. (C) Heating
(t*) and magnetization decay (tPDTC) times for four different initial states at
varying energy densities (34). At low energy densities, tPDTC (orange) are
substantially shorter than t* (magenta) and independent of frequency,
highlighting the trivial Floquet phase. At high energies, tPDTC is similar to t*,
highlighting the long-lived, frequency-controlled nature of the PDTC behavior. Thlocation of the observed crossover in energy density is in agreement with an
independent quantum Monte Carlo calculation (red and blue shaded regions)
(34). Error bars for the decay time correspond to fit errors, whereas error barfor the energy density correspond to statistical errors.
RESEARCH | REPORT
ynamics of the energy density
 contrast highlights an essential
t* can be extended by increasing
quency, no order survives beyond
stemisin the trivialFloquetphase.
t dynamics starting from the
 are markedly distinct (Fig. 3B).
ibits period doubling, with M >
ods and M < 0 for odd periods.
decay of this period-doubling
ectly controlled by the frequency
Third, the lifetime of the timeer mirrors the dynamics of the
 shown in Fig. 2B, demonstratet heating ultimately melts the
mes.
ng two additional initial states,
 stability of the PDTC phase as a
ergy density. Figure 3C depicts
ng time and the lifetime of the
ne order. Near the bottom of
 where no symmetry-breaking
he decay of the magnetization is
pendent and substantially faster
ng time scale. By contrast, near
 spectrum, where a symmetryIn this work, we report the experimental
observation of robust prethermal time-crystalline
behavior that persists beyond any early-time
transient dynamics. Our results highlight the
potential of periodic driving, in general, and
prethermalization, in particular, as a framework
for realizing and studying out-of-equilibrium
phenomena. Even in the presence of noise, we
find that the prethermal dynamics remain
stable, which suggests that an external bath
at sufficiently low temperature can stabilize the
prethermal dynamics for infinitely long times
(29). This stands in contrast to localizationbased approaches for stabilizing Floquet phases,
in which the presence of an external bath tends
to destabilize the dynamics. Our work points
to a number of future directions: (i) exploring
generalizations of Floquet prethermalization
to a quasi-periodic drive (36), (ii) stabilizing
Floquet topological phases (37, 38), and (iii)
leveraging nonequilibrium many-body dynamics for enhanced metrology (39).
REFERENCES AND NOTES
1. L. D. Landau, E. M. Lifshitz, Mechanics, Third Edition: Course
of Theoretical Physics, Volume 1 (Butterworth-Heinemann,
ed.3,1976).he Néel
pendent
e (2Tcreasing
tPDTC is
 (34).
 Heating
(t*) and magnetization decay (tPDTC) times for four different initial states at
varying energy densities (34). At low energy densities, tPDTC (orange) are
substantially shorter than t* (magenta) and independent of frequency,
highlighting the trivial Floquet phase. At high energies, tPDTC is similar to t*,
highlighting the long-lived, frequency-controlled nature of the PDTC behavior. The
location of the observed crossover in energy density is in agreement with an
independent quantum Monte Carlo calculation (red and blue shaded regions)
(34). Error bars for the decay time correspond to fit errors, whereas error bars
for the energy density correspond to statistical errors.
on July 13, 2021 http://science.sciencemag.org/ Downloaded from
Heff (Eq. 2). When such emer is present, the exact Flore approximately generated
r Heff for time T, followed by
This latter part suggests that
ne order is naturally captured
magnetization dynamics; the
nges the sign of the order
every period. As a result,
ssibilities for the prethermal
ding on the system’s energy
 If the prethermal state cor symmetry-respecting paranetization is zero and remains
s a period. Conversely, if the
corresponds to the symmetryagnet, the magnetization is
ernates every period. The redic, subharmonic dynamics
of a time crystal.
 these two regimes by mearrelation of the magnetization
1NXN
i¼1
sx
i ð Þt ! " sx
i ð Þ 0 ! " ð3Þ
ow–energy density Néel state
rve that M(t) quickly decays to
reement with the expectation
ilibhthe Floquet dynamics of the energy density
(Fig. 2A). This contrast highlights an essential
point: Although t* can be extended by increasing
the driving frequency, no order survives beyond
tprewhen the systemisin the trivialFloquetphase.
The Floquet dynamics starting from the
polarized state are markedly distinct (Fig. 3B).
First, M(t) exhibits period doubling, with M >
0 for even periods and M < 0 for odd periods.
Second, the decay of this period-doubling
behavior is directly controlled by the frequency
of the drive. Third, the lifetime of the timecrystalline order mirrors the dynamics of the
energy density shown in Fig. 2B, demonstrating that Floquet heating ultimately melts the
PDTC at late times.
By considering two additional initial states,
we explore the stability of the PDTC phase as a
function of energy density. Figure 3C depicts
both the heating time and the lifetime of the
time-crystalline order. Near the bottom of
the spectrum, where no symmetry-breaking
phase exists, the decay of the magnetization is
frequency-independent and substantially faster
than the heating time scale. By contrast, near
the top of the spectrum, where a symmetrybreaking ferromagnetic phase exists, the two
time scales are consistent with one another and
thus Floquet heating limits the PDTC lifetime.
Our results are consistent with a phase boundidihi=ðÞIn this work, we report the experimental
observation of robust prethermal time-crystalline
behavior that persists beyond any early-time
transient dynamics. Our results highlight the
potential of periodic driving, in general, and
prethermalization, in particular, as a framework
for realizing and studying out-of-equilibrium
phenomena. Even in the presence of noise, we
find that the prethermal dynamics remain
stable, which suggests that an external bath
at sufficiently low temperature can stabilize the
prethermal dynamics for infinitely long times
(29). This stands in contrast to localizationbased approaches for stabilizing Floquet phases,
in which the presence of an external bath tends
to destabilize the dynamics. Our work points
to a number of future directions: (i) exploring
generalizations of Floquet prethermalization
to a quasi-periodic drive (36), (ii) stabilizing
Floquet topological phases (37, 38), and (iii)
leveraging nonequilibrium many-body dynamics for enhanced metrology (39).
REFERENCES AND NOTES
1. L. D. Landau, E. M. Lifshitz, Mechanics, Third Edition: Course
of Theoretical Physics, Volume 1 (Butterworth-Heinemann,
ed. 3, 1976).
2. P. Mansfield, J. Phys. C Solid State Phys. 4, 1444–1452
(1971).
3. L. M. K. Vandersypen, I. L. Chuang, Rev. Mod. Phys. 76,
1037–1069 (2005).
4. H. Zhou et al., Phys. Rev. X 10, 031003 (2020).
5TOkaSKitamuraAnnuRevCondensMatterPhys10ing the PDTC phase. (A and B) (Top) Magnetization
 the Néel state (A) and the polarized state (B). For the Néel
decays to zero at time tpre (dashed vertical line), independent
ncy. For the polarized state, the subharmonic response (2T well beyond tpre, and its lifetime is extended upon increasing
. The lifetime of the prethermal time-crystalline order tPDTC is
the magnetization dynamics to an exponential decay (34).
s are of similar size as the point markers. (Bottom)
ynamics across the entire ion chain at w/J0 = 38. (C) Heating
(t*) and magnetization decay (tPDTC) times for four different initial states at
varying energy densities (34). At low energy densities, tPDTC (orange) are
substantially shorter than t* (magenta) and independent of frequency,
highlighting the trivial Floquet phase. At high energies, tPDTC is similar to t*,
highlighting the long-lived, frequency-controlled nature of the PDTC behavior. The
location of the observed crossover in energy density is in agreement with an
independent quantum Monte Carlo calculation (red and blue shaded regions)
(34). Error bars for the decay time correspond to fit errors, whereas error bars
for the energy density correspond to statistical errors.
REPORT
on July 13, 2021 http://science.sciencemag.org/ Downloaded from
it is present in Heff (Eq. 2). When such emergent symmetry is present, the exact Floquet dynamics are approximately generated
by evolving under Heff for time T, followed by
the action of G. This latter part suggests that
the time-crystalline order is naturally captured
by the system’s magnetization dynamics; the
action of G changes the sign of the order
parameter sx
i
! " every period. As a result,
there are two possibilities for the prethermal
dynamics, depending on the system’s energy
density (Fig. 1B). If the prethermal state corresponds to the symmetry-respecting paramagnet, the magnetization is zero and remains
unchanged across a period. Conversely, if the
prethermal state corresponds to the symmetrybreaking ferromagnet, the magnetization is
nonzero and alternates every period. The resulting 2T-periodic, subharmonic dynamics
is the hallmark of a time crystal.
We investigate these two regimes by measuring the autocorrelation of the magnetization
M tð Þ¼ 1
N
XN
i¼1
sx
i ð Þt ! " sx
i ð Þ 0 ! " ð3Þ
Starting with a low–energy density Néel state
(Fig. 3A), we observe that M(t) quickly decays to
zero at tpre, in agreement with the expectation
that the system equilibrates to the symmetryunbroken, paramagnetic phase. This behavior
ifiddtidittttthe Floquet dynamics of the energy density
(Fig. 2A). This contrast highlights an essential
point: Although t* can be extended by increasing
the driving frequency, no order survives beyond
tprewhen the systemisin the trivialFloquetphase.
The Floquet dynamics starting from the
polarized state are markedly distinct (Fig. 3B).
First, M(t) exhibits period doubling, with M >
0 for even periods and M < 0 for odd periods.
Second, the decay of this period-doubling
behavior is directly controlled by the frequency
of the drive. Third, the lifetime of the timecrystalline order mirrors the dynamics of the
energy density shown in Fig. 2B, demonstrating that Floquet heating ultimately melts the
PDTC at late times.
By considering two additional initial states,
we explore the stability of the PDTC phase as a
function of energy density. Figure 3C depicts
both the heating time and the lifetime of the
time-crystalline order. Near the bottom of
the spectrum, where no symmetry-breaking
phase exists, the decay of the magnetization is
frequency-independent and substantially faster
than the heating time scale. By contrast, near
the top of the spectrum, where a symmetrybreaking ferromagnetic phase exists, the two
time scales are consistent with one another and
thus Floquet heating limits the PDTC lifetime.
Our results are consistent with a phase boundary occurring at energy densityh i Heff =ð Þ NJ0 ≈ 2,
in agreement with independent numerical
lltiftMtCl(34)In this work, we report the experimental
observation of robust prethermal time-crystalline
behavior that persists beyond any early-time
transient dynamics. Our results highlight the
potential of periodic driving, in general, and
prethermalization, in particular, as a framework
for realizing and studying out-of-equilibrium
phenomena. Even in the presence of noise, we
find that the prethermal dynamics remain
stable, which suggests that an external bath
at sufficiently low temperature can stabilize the
prethermal dynamics for infinitely long times
(29). This stands in contrast to localizationbased approaches for stabilizing Floquet phases,
in which the presence of an external bath tends
to destabilize the dynamics. Our work points
to a number of future directions: (i) exploring
generalizations of Floquet prethermalization
to a quasi-periodic drive (36), (ii) stabilizing
Floquet topological phases (37, 38), and (iii)
leveraging nonequilibrium many-body dynamics for enhanced metrology (39).
REFERENCES AND NOTES
1. L. D. Landau, E. M. Lifshitz, Mechanics, Third Edition: Course
of Theoretical Physics, Volume 1 (Butterworth-Heinemann,
ed. 3, 1976).
2. P. Mansfield, J. Phys. C Solid State Phys. 4, 1444–1452
(1971).
3. L. M. K. Vandersypen, I. L. Chuang, Rev. Mod. Phys. 76,
1037–1069 (2005).
4. H. Zhou et al., Phys. Rev. X 10, 031003 (2020).
5. T. Oka, S. Kitamura, Annu. Rev. Condens. Matter Phys. 10,
387–408 (2019).
6. A. C. Potter, T. Morimoto, A. Vishwanath, Phys. Rev. X 6,
Fig. 3. Characterizing the PDTC phase. (A and B) (Top) Magnetization
dynamics, M(t), for the Néel state (A) and the polarized state (B). For the Néel
state, M(t) quickly decays to zero at time tpre (dashed vertical line), independent
of the drive frequency. For the polarized state, the subharmonic response (2Tperiodicity) persists well beyond tpre, and its lifetime is extended upon increasing
the drive frequency. The lifetime of the prethermal time-crystalline order tPDTC is
obtained by fitting the magnetization dynamics to an exponential decay (34).
Statistical error bars are of similar size as the point markers. (Bottom)
^x$magnetization dynamics across the entire ion chain at w/J0 = 38. (C) Heating
(t*) and magnetization decay (tPDTC) times for four different initial states at
varying energy densities (34). At low energy densities, tPDTC (orange) are
substantially shorter than t* (magenta) and independent of frequency,
highlighting the trivial Floquet phase. At high energies, tPDTC is similar to t*,
highlighting the long-lived, frequency-controlled nature of the PDTC behavior. The
location of the observed crossover in energy density is in agreement with an
independent quantum Monte Carlo calculation (red and blue shaded regions)
(34). Error bars for the decay time correspond to fit errors, whereas error bars
for the energy density correspond to statistical errors.
RESEARCH | REPORT
on July 13, 2021 http://science.sciencemag.org/ Downloaded from
(a)
(b)
FIG. 7 Prethermal discrete time crystal in a disorder-free
chain of L = 25 171Yb+ ions. (a) For initial states whose energy density (measured with respect to Heff) lies in the trivial
phase of the effective Hamiltonian (top panel), the dynamics of the magnetization is largely independent of the drive
frequency and quickly equilibrates to zero. Despite the rapid
decay of the magnetization, the energy density exhibits slow
Floquet heating. For initial states whose energy density lies
in the symmetry-broken phase of Heff (bottom panel), the
stroboscopic dynamics of the magnetization exhibit subharmonic oscillations (solid curves correspond to even periods
while dashed curves correspond to odd periods), whose lifetime extends with increasing frequency. The lifetime of this
prethermal time crystalline order is consistent with being cutoff by the slow Floquet heating time-scale. (b) Experimentally
measured phase diagram of a prethermal discrete time crystal
as a function of the energy density of the initial state. States
near the edge of the spectrum (i.e. which order with respect to
Heff) exhibit PDTC order while states in the trivial phase of
Heff do not exhibit prethermal time crystalline order. Figures
adapted from (Kyprianidis et al., 2021).
tion, M(t) = 1/N PN
i=1hσ
x
i
(t)ihσ
x
i
(0)i quickly decays to
zero, in agreement with the expectation that the system equilibrates to a symmetry- unbroken paramagnetic
state. On the other hand, starting from a polarized initial
state, M(t) exhibits period doubling (bottom, Fig. 7a),
whose lifetime is directly controlled by the frequency of
the drive. Moreover, in this latter case, the lifetime of the
time-crystalline order matches with t∗, consistent with
the intuition that Floquet heating ultimately melts the
PDTC at late times.
An intriguing open question is whether this melting
can be delayed or fully arrested by coupling the system
to a cold bath (Else et al., 2017). More broadly, the
stability and rigidity of many-body time crystalline order
in dissipative, open quantum systems [Fig. 8(c)] remains
an active area of exploration (Booker et al., 2020; Buˇca
and Jaksch, 2019; Buˇca et al., 2019; Chinzei and Ikeda,
2020; Dogra et al., 2019; Gambetta et al., 2019b; Gong
et al., 2018; Iemini et al., 2018; Keßler et al., 2020, 2019;
Keßler et al., 2021; Kongkhambut et al., 2022; Lazarides
et al., 2020; Lled´o et al., 2019; Lled´o and Szyma´nska,
2020; Seibold et al., 2020; Tucker et al., 2018; Zhu et al.,
2019). We return to it in Section V.
E. Periodically driven Bose-Einstein Condensates
Long-lived subharmonic responses have been explored
extensively in driven Bose Einstein condensates (BEC)
without disorder (Autti et al., 2018, 2021; Giergiel et al.,
2020; Hannaford, 2022; Kongkhambut et al., 2022; Liao
et al., 2019; Sacha, 2015, 2020; Smits et al., 2020, 2021,
2018; Wang et al., 2021b). A paradigmatic example is
provided by a BEC bouncing off an oscillating mirror
(Flatt´e and Holthaus, 1996; Sacha, 2015). Let us try
to understand this scenario by considering a particle under the influence of gravity which bounces off an oscillating mirror [Fig. 8(a)]. In the reference frame of the
mirror (in which the mirror is held constant at z = 0),
the particle’s gravitational potential energy is given by
U(z) = m(g + a cos(ωDt))z, with the position of the
particle at z > 0. Classically, a single particle in this
potential exhibits a 2:1 subharmonic response which is
conceptually equivalent to that of the driven non-linear
pendulum discussed in Sec. III.B (Flatt´e and Holthaus,
1996). In the quantum case, this leads to two “nonspreading wavepackets” localized to the double-minima
of the effective Floquet Hamiltonian, corresponding to
the two period-doubled orbits (Bialynicki-Birula et al.,
1994; Buchleitner and Delande, 1995; Buchleitner et al.,
2002; Flatt´e and Holthaus, 1996). However, in contrast to the classical case, quantum tunneling between
the two minima results in a finite lifetime, τ , for the
subharmonic oscillations. From the spectral perspective [Sec. III.B.3], this manifests as two Floquet eigenstates, |ψ1i and |ψ2i, whose relative Floquet eigenval-
18
ues are perturbed away from π → π + 1/τ . Intuitively,
these two Floquet eigenstates correspond to the “bonding” and “anti-bonding” configurations of the effective
double-well potential. When τ → ∞, the configurations
|ψ±i = √
1
2
(|ψ1i±|ψ2i) are exchanged under each period,
and a system prepared with a majority amplitude in one
or the other will thus exhibit SτB. But with tunneling,
these configurations slowly precess into each other over
the tunneling time τ , restoring the symmetry (Buchleitner et al., 2002; Flatt´e and Holthaus, 1996; Holthaus,
1995; Holthaus and Flatt´e, 1994; Sacha, 2015).
However, τ can be radically extended by replacing
a single particle with an N-particle Bose-Einstein condensate with an attractive contact interaction Hint =
−
g0
4
|Ψ(z)|
4
(Sacha, 2015). In appropriate units, the
Hamiltonian for the field operator Ψ is given by ˆ
Hˆ =
Z ∞
0
dz 
Ψˆ †
(z)

−
1
2
∂
2
z + (1 + a
g
cos(ωDt))|z|

Ψ( ˆ z)
−
g0
4
|Ψ( ˆ z)|
4
i
. (17)
Two approximations can be used to analyze the resulting
dynamics (Sacha, 2015): (i) taking N → ∞ while holding
g0N fixed, the dynamics reduce to a periodically driven
Gross-Pitaevskii equation (GPE). The GPE is a classical
Hamiltonian field theory over a complex field ψ(t, z), and
can therefore be efficiently simulated; (ii) one can project
the interacting dynamics onto the two nearly-degenerate
ground states (i.e. the aforementioned double-minima)
of the single particle Floquet Hamiltonian, effectively reducing the problem to two bosonic modes.
These approximations can be combined into three
cases. When both approximations are made (i.e. taking N → ∞ and also projecting to the two-mode picture), the dynamics exhibit a bifurcation transition that
produces period-doubling.(Sacha, 2015) Intuitively, due
to the attractive interaction, the Floquet energy is minimized when all particles inhabit the same well; tunneling between the wells is thereby suppressed because all
N → ∞ bosons must tunnel sequentially.
If one only considers the second approximation (i.e. finite N within the two mode picture), quantum fluctuations in the mode occupation remain, and it was shown
that the tunneling time increases exponentially with N,
τ ∝ e
αN (Sacha, 2015; Wang et al., 2021b). Thus, TTSB
is achieved not in the limit of large system size, but rather
in the limit of large particle number. However, the twomode approximation rules out the Floquet heating that
is generally presumed to occur in a driven many-body
system (D’Alessio and Rigol, 2014; Else et al., 2020b;
Khemani et al., 2019).
Finally, if one only considers the first approximation (i.e. N → ∞ but without taking the two-mode
limit), SτB effectively requires that the periodically
driven Gross-Pitaevskii equation is non-ergodic. This is
in contrast to the expectation that classical non-linear
Review
9
interacting via δ-contact potential one has to consider the following many-body Floquet Hamiltonian
HF =
! 2T
0
dt
! ∞
0
dz ψˆ
"
H(t) + g0
2 ψˆ†ψˆ − i∂t
#
ψˆ,
≈ −
J
2
$
ˆc
†
1ˆc1 − ˆc
†
2ˆc2
%
+
1
4
(U − 2U12)
×
"
(ˆc
†
1)
2
ˆc2
2 + (ˆc
†
2)
2
ˆc2
1 + 2ˆc
†
1ˆc1ˆc
†
2ˆc2
#
+ const., (22)
where U and U12 are equal to integrals over time and space
of products of the probability densities of two evolving localized wave-packets multiplied by g0. In equation (22) we
restricted to the Hilbert subspace spanned by the previously
described Fock states |n1, n2! and the bosonic "eld operator
ψˆ(z, t) ≈ u1ˆc1 + e−iωt/2u2ˆc2 where ˆc1 and ˆc2 are standard
annihilation operators. Such a restriction is valid provided the
interaction energy is very small and couplings to the complementary Hilbert subspace can be neglected. It will be the case
because the interaction energy per particle will be of the order
of the tunneling splitting J that is extremely small as compared to any other energy scale of the system. Eigenstates of
the Hamiltonian (22) correspond to many-body Floquet states
that are also eigenstates of the time translation operator TT
what is apparent when one realizes that there are two classes
of the eigenstates of (22). Eigenstates from the "rst class are
spanned by Fock states with only even occupations of the
e−iωt/2u2(z, t) mode while eigenstates from the other class by
Fock states with the odd occupations only (Sacha 2015b).
Assuming attractive (g0 < 0) interactions that are very
weak, i.e. N|U − 2U12| < J, the ground state |ψ0! of (22)
matches the non-interacting result, |ψ0! ≈ |N, 0!. However,
when
N|U − 2U12| > J, (23)
it is energetically favorable to collect all bosons in a single
localized wave-packet and consequently the ground state of
the Hamiltonian (22) is a Schrödinger cat-like state which
is clear if one writes such a many-body Floquet eigenstate
in another Fock basis |˜n1, ˜n2! where ˜n1 and ˜n2 = N − ˜n1
are occupations of the "rst localized wave-packet,
φ1 = (u1 + e−iωt/2u2)/
√
2, and the other localized wavepacket, φ2 = (u1 − e−iωt/2u2)/
√
2, respectively. Then, the
many-body ground state reads
|ψ0! ≈ |N, 0! + |0, N!
√
2 . (24)
The corresponding single particle probability density,
ρ1(z, t) = !ψ0|ψˆ†(z, t)ψˆ(z, t)|ψ0"
≈
N
2
!
|φ1(z, t)|
2 + |φ2(z, t)|
2"
, (25)
is plotted in "gure 3 at different time moments. The discrete
time translation symmetry is preserved in time evolution
of the many-body Floquet eigenstate |ψ0! but this state is
extremely vulnerable to any perturbation. After a measurement of a position x1 of a single particle, the symmetry is
gone because the quantum state of the remaining particles
Figure 3. Left panel: schematic plot of a system of N atoms
bouncing on an oscillating mirror and prepared in a many-body
Floquet state (24). Each of two atomic clouds moves with a period
2T but they exchange their positions after time T so that the entire
Floquet state is periodic with a period T. Right panel shows time
evolution of the corresponding single particle probability density
(25) for N = 104
, g0N = −0.5, ω = 1.1 and λ = 0.06. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by
the American Physical Society.
Figure 4. Left panel: schematic plot of a system of N atoms bouncing
on an oscillating mirror as in "gure 3 but after the measurement of
the position of a single atom—atomic cloud visible in the plot moves
with a period 2T. Right panel shows the results of the measurements
of positions of 100 atoms, i.e. at t = 0 one measures positions of
100 atoms, let the remaining atoms evolve and after T/2 one again
measures positions of 100 atoms and so on. The histograms presented
in the right panel indicate that time periodic evolution of the system,
after the spontaneous time translation symmetry breaking, can be
observed in a single experimental realization. The initial number of
atoms N = 104
 and the other parameters as in "gure 3. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by the
American Physical Society.
Rep. Prog. Phys. 81 (2018) 016401
9
interacting via δ-contact potential one has to consider the following many-body Floquet Hamiltonian
HF =
! 2T
0
dt
! ∞
0
dz ψˆ
"
H(t) + g0
2 ψˆ†ψˆ − i∂t
#
ψˆ,
≈ −
J
2
$
ˆc
†
1ˆc1 − ˆc
†
2ˆc2
%
+
1
4
(U − 2U12)
×
"
(ˆc
†
1)
2
ˆc2
2 + (ˆc
†
2)
2
ˆc2
1 + 2ˆc
†
1ˆc1ˆc
†
2ˆc2
#
+ const., (22)
where U and U12 are equal to integrals over time and space
of products of the probability densities of two evolving localized wave-packets multiplied by g0. In equation (22) we
restricted to the Hilbert subspace spanned by the previously
described Fock states |n1, n2! and the bosonic "eld operator
ψˆ(z, t) ≈ u1ˆc1 + e−iωt/2u2ˆc2 where ˆc1 and ˆc2 are standard
annihilation operators. Such a restriction is valid provided the
interaction energy is very small and couplings to the complementary Hilbert subspace can be neglected. It will be the case
because the interaction energy per particle will be of the order
of the tunneling splitting J that is extremely small as compared to any other energy scale of the system. Eigenstates of
the Hamiltonian (22) correspond to many-body Floquet states
that are also eigenstates of the time translation operator TT
what is apparent when one realizes that there are two classes
of the eigenstates of (22). Eigenstates from the "rst class are
spanned by Fock states with only even occupations of the
e−iωt/2u2(z, t) mode while eigenstates from the other class by
Fock states with the odd occupations only (Sacha 2015b).
Assuming attractive (g0 < 0) interactions that are very
weak, i.e. N|U − 2U12| < J, the ground state |ψ0! of (22)
matches the non-interacting result, |ψ0! ≈ |N, 0!. However,
when
N|U − 2U12| > J, (23)
it is energetically favorable to collect all bosons in a single
localized wave-packet and consequently the ground state of
the Hamiltonian (22) is a Schrödinger cat-like state which
is clear if one writes such a many-body Floquet eigenstate
in another Fock basis |˜n1, ˜n2! where ˜n1 and ˜n2 = N − ˜n1
are occupations of the "rst localized wave-packet,
φ1 = (u1 + e−iωt/2u2)/
√
2, and the other localized wavepacket, φ2 = (u1 − e−iωt/2u2)/
√
2, respectively. Then, the
many-body ground state reads
|ψ0! ≈ |N, 0! + |0, N!
√
2 . (24)
The corresponding single particle probability density,
ρ1(z, t) = !ψ0|ψˆ†(z, t)ψˆ(z, t)|ψ0"
≈
N
2
!
|φ1(z, t)|
2 + |φ2(z, t)|
2"
, (25)
is plotted in "gure 3 at different time moments. The discrete
time translation symmetry is preserved in time evolution
of the many-body Floquet eigenstate |ψ0! but this state is
extremely vulnerable to any perturbation. After a measurement of a position x1 of a single particle, the symmetry is
gone because the quantum state of the remaining particles
Figure 3. Left panel: schematic plot of a system of N atoms
bouncing on an oscillating mirror and prepared in a many-body
Floquet state (24). Each of two atomic clouds moves with a period
2T but they exchange their positions after time T so that the entire
Floquet state is periodic with a period T. Right panel shows time
evolution of the corresponding single particle probability density
(25) for N = 104
, g0N = −0.5, ω = 1.1 and λ = 0.06. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by
the American Physical Society.
Figure 4. Left panel: schematic plot of a system of N atoms bouncing
on an oscillating mirror as in "gure 3 but after the measurement of
the position of a single atom—atomic cloud visible in the plot moves
with a period 2T. Right panel shows the results of the measurements
of positions of 100 atoms, i.e. at t = 0 one measures positions of
100 atoms, let the remaining atoms evolve and after T/2 one again
measures positions of 100 atoms and so on. The histograms presented
in the right panel indicate that time periodic evolution of the system,
after the spontaneous time translation symmetry breaking, can be
observed in a single experimental realization. The initial number of
atoms N = 104
 and the other parameters as in "gure 3. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by the
American Physical Society.
a
(a) (b)
(c)
9
interacting via δ-contact potential one has to consider the following many-body Floquet Hamiltonian
HF =
! 2T
0
dt
! ∞
0
dz ψˆ
"
H(t) + g0
2 ψˆ†ψˆ − i∂t
#
ψˆ,
≈ −
J
2
$
ˆc
†
1ˆc1 − ˆc
†
2ˆc2
%
+
1
4
(U − 2U12)
×
"
(ˆc
†
1)
2
ˆc2
2 + (ˆc
†
2)
2
ˆc2
1 + 2ˆc
†
1ˆc1ˆc
†
2ˆc2
#
+ const., (22)
where U and U12 are equal to integrals over time and space
of products of the probability densities of two evolving localized wave-packets multiplied by g0. In equation (22) we
restricted to the Hilbert subspace spanned by the previously
described Fock states |n1, n2! and the bosonic "eld operator
ψˆ(z, t) ≈ u1ˆc1 + e−iωt/2u2ˆc2 where ˆc1 and ˆc2 are standard
annihilation operators. Such a restriction is valid provided the
interaction energy is very small and couplings to the complementary Hilbert subspace can be neglected. It will be the case
because the interaction energy per particle will be of the order
of the tunneling splitting J that is extremely small as compared to any other energy scale of the system. Eigenstates of
the Hamiltonian (22) correspond to many-body Floquet states
that are also eigenstates of the time translation operator TT
what is apparent when one realizes that there are two classes
of the eigenstates of (22). Eigenstates from the "rst class are
spanned by Fock states with only even occupations of the
e−iωt/2u2(z, t) mode while eigenstates from the other class by
Fock states with the odd occupations only (Sacha 2015b).
Assuming attractive (g0 < 0) interactions that are very
weak, i.e. N|U − 2U12| < J, the ground state |ψ0! of (22)
matches the non-interacting result, |ψ0! ≈ |N, 0!. However,
when
N|U − 2U12| > J, (23)
it is energetically favorable to collect all bosons in a single
localized wave-packet and consequently the ground state of
the Hamiltonian (22) is a Schrödinger cat-like state which
is clear if one writes such a many-body Floquet eigenstate
in another Fock basis |˜n1, ˜n2! where ˜n1 and ˜n2 = N − ˜n1
are occupations of the "rst localized wave-packet,
φ1 = (u1 + e−iωt/2u2)/
√
2, and the other localized wavepacket, φ2 = (u1 − e−iωt/2u2)/
√
2, respectively. Then, the
many-body ground state reads
|ψ0! ≈ |N, 0! + |0, N!
√
2 . (24)
The corresponding single particle probability density,
ρ1(z, t) = !ψ0|ψˆ†(z, t)ψˆ(z, t)|ψ0"
≈
N
2
!
|φ1(z, t)|
2 + |φ2(z, t)|
2"
, (25)
is plotted in "gure 3 at different time moments. The discrete
time translation symmetry is preserved in time evolution
of the many-body Floquet eigenstate |ψ0! but this state is
extremely vulnerable to any perturbation. After a measurement of a position x1 of a single particle, the symmetry is
gone because the quantum state of the remaining particles
Figure 3. Left panel: schematic plot of a system of N atoms
bouncing on an oscillating mirror and prepared in a many-body
Floquet state (24). Each of two atomic clouds moves with a period
2T but they exchange their positions after time T so that the entire
Floquet state is periodic with a period T. Right panel shows time
evolution of the corresponding single particle probability density
(25) for N = 104
, g0N = −0.5, ω = 1.1 and λ = 0.06. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by
the American Physical Society.
Figure 4. Left panel: schematic plot of a system of N atoms bouncing
on an oscillating mirror as in "gure 3 but after the measurement of
the position of a single atom—atomic cloud visible in the plot moves
with a period 2T. Right panel shows the results of the measurements
of positions of 100 atoms, i.e. at t = 0 one measures positions of
100 atoms, let the remaining atoms evolve and after T/2 one again
measures positions of 100 atoms and so on. The histograms presented
in the right panel indicate that time periodic evolution of the system,
after the spontaneous time translation symmetry breaking, can be
observed in a single experimental realization. The initial number of
atoms N = 104
 and the other parameters as in "gure 3. Reprinted
"gure with permission from Sacha (2015b), Copyright (2015) by the
American Physical Society.
FIG. 8 (a) Schematic depicting N atoms bouncing off an
oscillating mirror (Sacha, 2015). (b) Numerical simulations
of the scenario in (a) shows that the time evolution of the
atomic density exhibits SτB. At each time shown, the positions of 102
atoms (out of 104
) are measured and a histogram
of those positions is depicted. (c) A Bose-Einstein condensate
in a transversely pumped high-finesse optical cavity can realize signatures of SτB in an open system. In particular, the
atom-cavity system can exhibit a period-doubled oscillation
between distinct density wave patterns (Keßler et al., 2021).
Figures adapted from (Keßler et al., 2021; Sacha, 2015; Sacha
and Zakrzewski, 2017).
field theories are generically ergodic (the integrability of
the isotropic, undriven GPE being a fine-tuned exception). However, this expectation may not apply to the
present situation. Due to the gravitational confining potential, the dynamics are effectively confined to a zerodimensional region near the minima of the double-well.
This is in contrast to the Gross-Pitaevskii equation in an
isotropic potential or an array of coupled pendula, which
each have an extensive density of states.
So, while the number of degrees of freedom is formally
infinite, it may be that the KAM theorem still applies because there are effectively only a few degrees of freedom
that are resonant with the periodic drive. Thus, KAM
might protect SτB in this scenario as it does for a single
particle in a double-well Floquet potential (Sec. III.B.4).
Interestingly, in the absence of periodic driving, this is
indeed the case; specifically, it has been proven that the
undriven GPE in a double-well potential breaks ergodicity. Below a critical energy, a condensate becomes “selftrapped” in one of the minima (Albiez et al., 2005; Jackson and Weinstein, 2004). It is perhaps then plausible
that the driven GPE can exhibit the same phenomena,
but in the rotating frame of the 2:1 resonance [Fig. 8(b)].
Numerical simulations of the driven GPE support this
interpretation (Kuro´s et al., 2020; Sacha, 2015).
Finally, there is of course the question of what occurs
when one makes neither of the two aforementioned ap-
19
proximations. Exact answers are difficult to obtain in
this regime, as it is a full quantum many-body problem, but numerical results have been obtained within
time-dependent Bogoliubov theory (Kuro´s et al., 2020)
and the truncated Wigner approximation (Wang et al.,
2021a). Both conclude that out to thousands of driving
periods, the boson population remains almost entirely
within the two modes, with no evidence for heating.
These findings support the conclusion of the two-mode
approximation (with finite N), where τ ∝ e
αN . Of course
such numerical simulations cannot definitively rule out
exponentially slow depopulation and heating (Sec. IV.D),
as might occur in a prethermal time-crystal (Else et al.,
2017; Machado et al., 2019; Sacha, 2020). However, if
one accepts the conclusion that as N → ∞, the GPE can
generically break ergodicity in this setting (as it does in
a static double well potential), the possibility that Floquet heating is absent out to infinite times even for the
driven GPE, seems like a reasonable (albeit, still surprising) possibility.
Finally we comment on the contention that timecrystals in driven BECs are “effectively few-body” (Khemani et al., 2019). This is partly a matter of nomenclature. On the one hand, these systems are clearly not
few-body as the interaction, g0, and the limit N → ∞
are necessary for SτB. Furthermore, while not rigorously
proven (much like Floquet MBL is also not rigorously
proven), the authors of this Colloquium find it plausible that SτB could be stable up to times, τ ∝ e
αN , even
when the physics is treated as a full many-body problem.
Again, much like the situation with MBL, this “plausibility” is bolstered by the fact that the undriven GPE in
a double-well potential does, in fact, break ergodicity.
On the other hand, it seems that SτB is only stable
because of the reduced dimensionality induced by the
gravitational confinement, which effectively ensures the
accuracy of the two-mode approximation; no such picture
would be obtainable for the MBL setting (Sec. IV.B).
We venture that a more useful distinction is the nature
of the thermodynamic limit being taken. In the case
of MBL time-crystals (or the driven, open time-crystals
of Sec. V), true SτB is achieved in the thermodynamic
limit L → ∞, with τ ∼ e
L/ξ, keeping intensive quantities fixed. In the case of the driven BEC, due to the
confining gravitational potential, the system size L is not
relevant (in this sense the problem is zero dimensional)
and the problem reduces to being effectively few-mode,
even though the physics is realized in a full, many-body
system. In this setting, SτB is recovered in the limit
N → ∞, keeping g0N fixed, with τ ∼ e
αN .
An intriguing probe of this distinction would be to consider a 2D generalization of the driven BEC: bosons are
gravitationally confined in the z direction, but propagate
freely along x. In this case, the density of states is extensive in x, and domain walls between the two perioddoubled orbits can form. It is natural to suppose that
SτB is prethermal in this case, as could be evaluated in
the N → ∞ limit using the 2D GPE.
V. OPEN, PERIODICALLY-DRIVEN SYSTEMS AND
STOCHASTIC DYNAMICS
Our discussion thus far has focused on closed systems
in which the dynamics are deterministic, x → Φ(x).
However, when a system is coupled to an environment,
it is often fruitful to model the effect of the environment’s chaotic motion as noise (most-conveniently taken
to be Markovian), so that the dynamics become effectively stochastic. Rather than focusing on a particular microstate, one instead considers a probability distribution over microstates ρ(x, t) which evolves under a
“master equation,” for example the Fokker-Planck equation. Integrating the master equation over one Floquet
cycle then produces a discrete update of the distribution, ρ(x, t + T) = Φ[ρ(x, t)]. In classical mechanics this
results in a probability distribution over canonical coordinates ρ(x = {p, q}, t) which evolves under a Markov
process, ρ(x
0
, t + T) = R
Φ(x
0
|x)ρ(x, t)dx, where Φ(x
0
|x)
are the Markov transition probabilities. In the quantum
case, we have a density matrix ˆρ(t) which evolves under a
“quantum channel” ˆρ → Φ[ˆρ]. One can also in principle
consider non-Markovian baths, a point to which we will
return.
The definition of SτB given in Eq. (3) generalizes to
the open case by measuring the local observable, O, in expectation, and stability can be defined by requiring SτB
be robust to perturbations of the stochastic dynamics
subject to locality and any other dynamical constraints
one is interested in [Fig. 8(c)]. The environment is both
good and bad for SτB. On the one hand, coupling to
an environment introduces friction: the energy and entropy produced by the periodic drive can now be absorbed by the bath, which can prevent the long-time
Floquet heating which would otherwise destroy SτB in
the absence of MBL. This tends to help stabilize spontaneous time translation symmetry breaking. On the other
hand, if the environment is at finite temperature, the inevitable noise which results may occasionally conspire to
cause phase slips in the period-doubled motion. Roughly
speaking, if noise nucleates phase slips at rate 1/τ , the
SτB has a finite auto-correlation time τ and there is no
true long-range order. The interplay of a periodic drive,
interactions, dissipation, and noise results in a truly nonequilibrium situation which is exceptionally rich – just
like the world around us (Booker et al., 2020; Buˇca and
Jaksch, 2019; Buˇca et al., 2019; Chinzei and Ikeda, 2020;
Dogra et al., 2019; Gambetta et al., 2019b; Gong et al.,
2018; Iemini et al., 2018; Keßler et al., 2020, 2019; Keßler
et al., 2021; Kongkhambut et al., 2022; Lazarides et al.,
2020; Lled´o et al., 2019; Lled´o and Szyma´nska, 2020; Seibold et al., 2020; Tucker et al., 2018; Zhu et al., 2019).
20
FIG. 9 Arnold tongues of the damped Matthieu equation.
The x-axis is the drive frequency expressed via the dimensionless ratio a = (2ω0)
2
/ω2
D, while the y-axis is the drive
amplitude δ. Contours indicate the critical drive amplitude
required for resonance when the coefficient of friction takes a
given value c. When c > 0, the period-double solution (a = 1)
onsets only at finite δ. Figure adapted from Pedersen, 1980.
A. “Activated” time-crystals
A classical realization of this interplay is given by
Langevin dynamics. Due to the coupling with the environment, each degree of freedom (q, p) experiences an
additional Langevin force FL(t) = −ηq˙ + f(t). Here η is
the friction coefficient and f(t) is a white-noise stochastic force with auto-correlation function hf(t)f(t
0
)i =
2ηT δ(t − t
0
), where T is the temperature of the bath.
The total force is obtained by adding FL to the timedependent Hamilton’s equations, ˙p = −∂qH(t) + FL(t).
This leads to a master equation – the Fokker-Planck
equation – of the general form ∂tρ({p, q}, t) = L[ρ], where
L is the Fokker-Planck operator. Integrating the FokkerPlanck equation over one Floquet cycle of the the drive
then gives the discrete-time update ρ(t + T) = Φ[ρ(t)].
Note that we are assuming the environment remains
in equilibrium at temperature T, and so instantaneously
satisfies the fluctuation-dissipation theorem which relates
the magnitude of the friction η and the noise 2ηT. If H(t)
were time-independent, this would ensure (via detailedbalance) that the system relaxes to the canonical ensemble at long-times where SτB is forbidden (Bruno, 2013;
Nozi`eres, 2013; Watanabe and Oshikawa, 2015). But
when H(t) is periodically driven, this need not be the
case: a non-equilibrium steady state can develop in which
energy and entropy flows from the drive to the bath via
the system.
We can now return to the question of period-doubling
in open classical many-body systems such as the Faradaywave instability and coupled pendula (see e.g. earlier
discussions surrounding Eq. (12) and Sec. III.A). For
small oscillations and weak damping, the friction results in a damped Mathieu equation of the general form
q¨k = −

ω
2
k + δk cos(ωDt)

qk − γkq˙k. The sub-harmonic
responses of this model have been studied extensively
NATURE PHYSICS ARTICLES
On the other hand, if the bath is in equilibrium at finite temperature T,
the fluctuation-dissipation theorem implies that friction must come
with noise49. In classical systems, this noise can be captured as a
Langevin force, F ( )t q =−η ξ ̇+ ( )t B , on each coordinate q, where
η is the strength of the friction and ξ(t) is a stochastic force with
variance, ξ ξ ( )t t( )′ ′ =2 ( η δT t−t ). Taking η>0, T=0 reduces to
the damped case where period-doubling is easily stabilized, while
a combination of finite T and driving results in a truly non-equilibrium situation. The question concerning the existence of ‘classical
discrete time crystals’ (CDTC) can then be posed as follows: in what
dimensions can a classical many-body system, coupled to an equilibrium bath, exhibit rigid subharmonic entrainment for either the
closed case (η=0), the zero-temperature case (η>0, T=0) or the
finite temperature case (η, T>0)?
Because the T=0 (no noise) case is already known to feature
rigid subharmonic entrainment, in this work we focus on T>0.
Furthermore, if a CDTC exists in d* dimensions, it will presumably
exist for all d≥d*, so we focus on the most delicate case: T>0 in
one dimension (1D). Although an equilibrium phase transition is
impossible in 1D, might there nevertheless be a non-equilibrium
dynamical phase transition between a period-doubled CDTC and
a symmetric phase?
In this work, we first argue, based on remarkable results due
to Gács50–52 and Toom53–55, that in principle true CDTCs, with an
infinite autocorrelation time, are possible in all dimensions d>0
(ref. 56). However, in 1D the construction is so baroque that we
cannot yet explicitly prove this conjecture theoretically or numerically. To this end, we instead investigate in detail a more physical Hamiltonian, the parametrically driven Frenkel–Kontorova
(FK) model. The basic idea is simple: each nonlinear oscillator in
the chain undergoes a 2:1 parametric resonance, and we couple
the oscillators together to try and stabilize the CDTC phase at
finite temperature. We find that this model exhibits an intriguing
line of first-order dynamical phase transitions, between an ‘activated’ period-doubled CDTC and a symmetry-unbroken phase,
that terminates at a critical point (Figs. 1 and 2). The activated
CDTC is not a true time crystal; rather, it has has an autocorrelation time that diverges exponentially as T→0. Because of this
exponentially diverging timescale, it would be extremely difficult
in experiments to distinguish between an activated CDTC and a
true, long-range-ordered CDTC; indeed, to detect this difference
we must conduct careful numerical experiments over many millions of Floquet cycles.
Before diving into the details, let us emphasize the key characteristic of a true long-range-ordered CDTC, namely, the existence
of period-doubling with an infinitely long autocorrelation time τ,
which is stable to small perturbations of the dynamics. More precisely, if one considers a model of periodically driven oscillators
with position coordinates qi
, the autocorrelation time τ of perioddoubling can be quantified as ⟨ ⟩ ∝ − − ∕τ q n( ) t q (0) ( 1) e i i
n nt
D D , where
tD is the period of the drive and 〈 〉 indicates averaging over noise
realizations. For low but finite temperatures, the period-doubling
we observe in the driven FK model exhibits only an activated autocorrelation time, τ ≈ Δ ∕ ( ) T e eff T, where Δeff is an effective activation
barrier. Thus, in 1D, the CDTC order of the FK model we study
survives only to exponentially long, but not infinite times. Despite
the activated behaviour of the period-doubling, we nevertheless
find a first-order dynamical phase transition where τ(T) drops discontinuously and period-doubling is completely destroyed (Fig. 2).
In 1D, such a first-order phase transition would be impossible in
equilibrium57.
This leaves the question of CDTCs at a peculiar point: although
we believe a true CDTC is in principle possible in 1D, the obvious
candidate model is only exponentially close to one. It may be that
the full complexity of Gács’ construction, which we now explain, is
in fact required.
Conjecture on the existence of classical time crystals. Although
our ultimate interest is to understand the possibility of time crystals in open Hamiltonian systems, it is first worth considering a
more general class of dynamical systems, ‘probabilistic cellular
automata’ (PCA). Recall that a deterministic cellular automata
(CA) is a set of spins {σi
}, where σi∈{1, 2, ..., N}, with a discrete
update rule σi→T[σi−1, σi
, σi+1]58. In a PCA, the system is instead
described by a probability distribution P[{σ }] i over spin configurations, which is updated by a local Markov process; that is, each
σi
 is updated with a probability distribution that depends only on
itself and its neighbours. One way to obtain a PCA is to start with
a deterministic CA and perturb it by stochastic errors; for example,
with probability E≪1, a spin can violate the transition rule and flip
into a random state (the precise statement of such an error model
can be found in ref. 51).
Given that the PCA update rule is discrete time-translationinvariant, one can then ask if the long-time probability distribution can ever oscillate with period two, thereby realizing a time
crystal. For a deterministic CA, a time crystal is trivially obtained
by letting binary spins transform under the rule 0↔1 (this is analogous to our previous discussion of fine-tuning, or introducing
friction but no noise). However, any infinitesimal rate of errors
will desynchronize the spins and the autocorrelations will decay
over a timescale τ~1/E. Time
j
Fig. 1 | Period-doubled dynamics ‘boil’ out of a uniform initial state. In the
main panel we present a stroboscopic view qj
(2ntD), with time n running
down vertically (0<n<1,200) and space j running horizontally over the
nosc=100 oscillators. The colour scale shows qj<0 as red, qj>0 as blue
and qj≈0 as white. Note that we strobe every two driving periods, which
is the frequency of the subharmonic response. Hence, the displayed phase
of the oscillators varies slowly. A detail of a smaller region strobed at
the driving frequency, qj
(ntD), is shown in the inset. The period-doubled
oscillations qj
(ntD)∝(−1)n
 are now manifest. Strikingly, the correlations
are antiferromagnetic both in time and space, even though the oscillators
are coupled together ferromagnetically (ωD =1.958, g=0.065, δ=0.067,
η=0.003, T=0.004). In the final state, there is a finite density of π-domain
walls between the two different period-doubled solutions.
NATURE PHYSICS | VOL 16 | APRIL 2020 | 438–447 | www.nature.com/naturephysics 439
FIG. 10 Domain walls between different period-doubled solutions of the parametrically driven 1D Frenkel-Kontorova
model (Eq.(12)) in contact with a finite-temperature
Langevin bath. Colors indicate the amplitude of the j-th
oscillator observed at even stroboscopic times qj (t = 2nT),
with time running vertically. Inset, the oscillations at stroboscopic times qj (nT), which reveal the period doubling. Figure
adapted from (Yao et al., 2020).
(Hayashi, 1953; Pedersen, 1980, 1935; Taylor and Narendra, 1969). As shown in Fig. 9, for γk > 0 the subharmonic response acquires a finite threshold value for
the drive amplitude δk, and modes outside the resonance
tongues are damped. Absent noise, SτB is then realized as a sharp many-body bifurcation transition as some
combination of driving frequency, amplitude or damping
strength is tuned into the 2:1 parametric resonance of a kmode. For strongly viscous Faraday waves, the equations
of motion are somewhat more complex, but the conclusion are similar (Edwards and Fauve, 1994; Kumar and
Tuckerman, 1994).
However, noise (i.e. finite temperatures, T > 0) induces fluctuations between the different cycles of the
SτB, leading to a finite auto-correlation time. Recall
from our discussion of prethermal systems (Sec. III.B.1
and Sec. IV.D) that we may transform to a rotating
frame K(t): H(q, p, t) → H(P, Q, t) = Heff(Q, P) + V (t)
in which the driving V (t) is weak. For a single pendulum
(Eq. 6), Heff takes the form of a double-well potential.
The noise will then lead to activated hopping between
the minima at rate 1/τ = e
−∆/kBT
, where ∆ is the quasienergy barrier between the two minima. Thus, at finite
temperature, a single pendulum is no longer a true timecrystal, but rather an “activated” time-crystal in which
the autocorrelation time of the SτB diverges exponentially with temperature.
The problem is richer when coupling the pendula into
an array, where Heff approximately takes the form of an
Ising model (recall Sec. III.B.4 for e.g. the definition of
21
P∗),
Heff ≈
X
i

(Pi − P∗)
2
2
+ a cos(2Qi)

+
g˜
2
X
hi,ji
(Qi − Qj )
2
,
(18)
where the parameters a depends on {δ, , ωD/ω0} (from
Eq. 12) and ˜g is the transformed coupling strength.
The low quasi-energy configurations are then localized domain walls between the different period-m orbits.
These domain walls are easily observed when numerically
simulating a 1D coupled array of pendula [Eq. (18)] in
the presence of the Langevin noise, as shown in Fig. 10.
Indeed, one observes a gas of domain walls undergoing
Brownian motion due to the noise, occasionally nucleating or annihilating in pairs. (Yao et al., 2020) studied
the motion of these domain walls in detail and found that
it leads to a decay in the SτB autocorrelation function,
hqi(t = nT)qi(t = 0)i ∼ (−1)ne
−t/τ . The decay rate τ is
proportional to the density of domain walls, which is in
turn related to the temperature of the bath through an
Arrhenius law, τ ∼ e
∆/kBT
, where ∆ is now the quasienergy activation barrier required to nucleate a domain
wall.
(Yao et al., 2020) found numerically that in 1D, collective effects can cause the barrier ∆ to drop discontinuously as the parameters (e.g. δ or ωD) are varied, indicating a non-equilibrium phase transition at which SτB
is completely destroyed. Without careful examination
of the temperature dependence at low T, this transition
might easily be mistaken as evidence for the existence of
a “true” SτB phase ensconced within a non-equilibrium
phase transition, while in reality the low temperature behavior is always activated.
Naively, the existence of a finite critical temperature,
Tc, for equilibrium Ising symmetry breaking in dimensions two and greater suggests that the SτB domain walls
cannot proliferate for T < Tc, which would thereby stabilize time crystalline order to infinite times. However,
in the damped system this is not correct. To see why,
(Yao et al., 2020) evaluated the effect of the Langevin
force in the rotating frame and found two contributions.
First, the {Q, P} experience a Langevin force at the same
temperature T, which locally equilibriates Heff, explaining the activated processes discussed above. Second, the
effective Hamiltonian acquires a new contribution from
the friction η, of the form P
i
ηP∗Qi
. Its physical origin
is that in the rotating frame, P encodes the amplitude
of the oscillation (cf. Eq. (7)), and because the friction
prefers to damp the amplitude, this equates to a net force
on Q. The net potential, V ≈ a cos(2Q)+ηP∗Q, then biases Q to “roll downhill”, which following Eq. (7), would
unlock the response from ωD/2. The bias leads to a net
force on the domain walls which causes nucleated islands
to grow (Yao et al., 2020), even though both sides of the
domain wall are related by the Z2 time-translation symmetry. This net force destroys the possibility of phase
coexistence. Thus, even in 2D and greater, the timecrystalline response in this and similar models still exhibits an activated auto-correlation time. Intriguingly,
a closely related effect has been studied in the context
of probabilistic cellular automata, (Bennett et al., 1990)
which are introduced in Sec. V.D.
As η → 0, the magnitude of the aforementioned force
goes to zero and the density of domain walls can then
undergo a transition analogous to the equilibrium Ising
transition. However, once η → 0, one needs to again
worry about heating from the residual time-dependent
part of the drive (this is precisely related to the prethermal situation discussed in Sec. IV.D).
In summary, the existence of Heff provides a unifying framework for three regimes of time-crystalline behavior: in the closed cased (η = T = 0), one has the
prethermal scenario where heating destroys SτB after
an exponentially long time τ ∼ e
ωD/J ; in the open case
(η > 0, T > 0), the environment nucleates domain walls
which destroy the SτB on an exponentially activated
time-scale τ ∼ e
∆/kBT
, where ∆ is a quasi-energy barrier;
and finally for the purely dissipative case η > 0, T = 0,
there is true SτB conceptually analogous to that of the
coupled map lattice (Sec. II.A).
B. Experimental realizations of activated time-crystals:
pendula, AC-driven charge density waves, and fractional
Shapiro steps
Several experiments on open many-body systems have
observed subharmonic responses which may be interpreted within the framework of activated SτB. One obvious example is a shaken pendulum treated as a macroscopic object of ∼ 1023 particles. The coupled oscillator
array of Eq. (12), for example, can be understood as a
macroscopic pendulum composed of atoms, qi
, when accounting only for its 1D width. The effect of noise on such
systems is of practical interest; for example parametric
resonance of a mesoscopic mechanical oscillator such as
an AFM tip (Rugar and Gr¨utter, 1991) is a standard tool
for mass and force sensing. In perfect isolation, driving will generate stresses on the oscillator, causing the
phonon modes (qk6=0) to absorb a portion of the driving
power, heating up the system and (at long times) melting the oscillator. This is the prethermal scenario, though
some work remains to rigorously prove there is a regime
in which the time-scale increases exponentially (Mori,
2018; Ye et al., 2021). Contact with a bath (e.g., air at
T = 293K) prevents the oscillator from melting, and it is
helpful to estimate the resulting activation time. In particular, the nucleation of a “domain wall” corresponds to
ripping the oscillator in half, an energy scale so many orders of magnitude above T = 293K, that the time-scale is
inconceivable. However, collisions with an unlikely con-
22
spiracy of air molecules can also cause the entire oscillator
to collectively hop between the two quasi-energy minima;
using Eq. (12), one can estimate the quasi-energy barrier
for such a fluctuation as ∆ ∼ 2δ(2 − ωD/ω0).
At scales of kilograms, meters, and room-temperature,
∆/kBT again results in an inconceivably long time-scale.
However, for mesoscopic resonators it can be highly relevant. An application of this effect is found in nanoscale
mass sensing based on parametric oscillation of an AFM
tip. In order to weigh an object attached to the tip, one
detects the sharp jump in the amplitude of oscillations as
the detuning 2 − ωD/ω0 is driven near parametric resonance; the precise location of the jump is highly sensitive
to the total mass. However, finite-T noise rounds out
the transition into a non-linear crossover, an effect which
is experimentally observable and limits the practical resolution of parametric-resonance-based sensing (Prakash
et al., 2012; Zhang and Turner, 2004).
Two more intrinsically mesoscopic examples, which
can be recast in the language of activated time-crystalline
order, are AC-driven charge density waves (CDW) and
fractional Shapiro steps in Josephson junction arrays.
Both have received tremendous experimental attention;
since the two systems are conceptually equivalent (Bohr
et al., 1984; MacDonald and Plischke, 1983), we will
largely focus on the former. In a charge density wave material such as NbSe3 (Gr¨uner, 1988), the electron density
spontaneously develops a charge density modulation at
twice the Fermi wavevector, n(x) ∼ n0 cos(2kF x + θ(x)),
where θ is the slowly varying phase of the CDW. Treating
θ as a single macroscopic degree of freedom, one obtains
a phenomenological equation of motion given by (Gr¨uner
et al., 1981):
¨θ + (ω0τ )
−1 ˙θ + sin θ = E(t)/ET (19)
where sin θ accounts for the potential that pins the CDW,
ω0τ is a relaxation time (note that time is rescaled by
the natural oscillation frequency ω0) due to dissipation
from the material, E(t) is the applied bias, and ET is
the threshold bias for transport. This is the equation of
motion for a damped and driven pendulum. When E(t)
is larger than the threshold ET , the system enters into a
sliding state with h∂tθi 6= 0, generating a finite current.
In the experiments of interest, a bias is applied with
both DC and AC components, E(t) = Edc+Eac cos(ωDt).
In the sliding state, the motion of the CDW over the periodic pinning potential defines a frequency scale ωdc ≡
h
˙θi ≈ ω0τ
Edc
ET
. When ωdc =
p
q
ωD, commensuration effects allow the AC-oscillations to assist the motion of
θ over the potential. Since the current Idc is proportional to ωdc, commensuration can lead to a plateau in
Idc whenever ωdc ≈
p
q
ωD. This leads to the emergence
of a “devil’s staircase” of plateaus (Brown et al., 1984;
Thorne et al., 1987b; Zettl and Gr¨uner, 1983) in the IV curve as Edc is swept at fixed Eac (see Fig. 11 which
depicts dV /dI versus the voltage V ).
VOLUME 52, NUMBER 25 PHYSICAL REVIEW LETTERS 18 JUNE 1984
25-
C?:
bQ
NbSe~
T=42K 1/2
2/5 2/5
(aj V,(=SOmV
1/2 1/1
2/5
2/3
C3
C:
CD
CD
J,
15-
50=
20-
I5-
-20 -10 I I I
0
sample voltage V (mV)
I
10 20
FIG. 1. Differential resistance vs dc sample voltage (a) with and (b) without applied rf voltage at 25 MHz. The peaks
in (a) correspond to steps in the direct I- V curve. A few peaks are identified by p/q (see text).
sured with and without externally applied rf voltage
at co,„t/2n = 25 MHz. For the rather low rf voltage
used here, ET is not reduced from the value in the
absence of rf, but there appears a whole family of
peaks at impressed dc current such that
p~ext = q int~ (3)
where p and q are integers. The ratio cu;„$2rrIcDw
was found to be 30 MHz cm2/A in agreement with
earlier studies. ' A few of the peaks are identified
by p/q in the figure. The identifications were confirmed for several p/q by plotting Icnw vs co,„, and
checking that the slopes were indeed p/q times that
for the fundamental. The features with small p and
q are more conspicuous, being both taller and wider. Figure 1 is a typical trace. By varying V,f and
~e„,, either more or fewer steps can be observed.
While the dependence on these parameters is not
strong, substantially increasing or decreasing either
V,f or co,„,significantly reduces the number of steps
which can be observed.
The steps with q =1, p ~ 1 have been studied
previously " and are well known to arise from frequency locking between the internal CDW (or
Josephson) frequency rv;„, and all harmonics pt0, „ of the applied rf field. The harmonics of m, „, are
induced by the inherent nonlinearity of the system.
Direct spectral analysis of the current oscillations'
in the absence of applied rf reveals rich harmonic
current, with intensity of the harmonics qco;„, decaying slowly with q. Hence it is natural to interpret
the peaks as regions in which any harmonic of the
internal frequency locks to any harmonic of the
external field. ' To the extent that mode locking
within such regions is complete, the CDW is unable
to respond to changes in the applied dc voltage, and
the resistance rises to that of the normal electrons
alone. In the present experiment, the steps have
lower resistance than the normal electrons, indicating that the locking is not complete. The tendency
to lock is weaker for larger p and q.
It is largely agreed that complete mode locking
occurs for Eq. (2) only because of the inertial
term. ~' ' In NbSe3 the inertial term is negligible
up to several hundred megahertz. ' The argument,
based on the frequency-dependent conductivity
2278
FIG. 11 Differential resistance measurements, dV /dI, in the
charge density wave system NbSe3. A bias voltage V (t) =
Vdc + Vrf cos(ωDt) is applied, and the DC component of the
resistance dVdc/dIdc is measured, holding Vrf and ωD fixed.
Sharp peaks in the resistance correspond to plateaus in the
I-V curve. The location of these peaks can be attributed to a
motion of the CDW in which it shifts by p/q wavevectors per
driving period, resulting in a subharmonic response between
the AC components of the voltage and current. In the absence
of the AC drive (panel b), the subharmonic response is absent.
Figure adapted from (Brown et al., 1984).
Most notably, for q 6= 1 (see for example the prominent
peak in Fig. 11 for p/q = 1/2), the response is subharmonic: the CDW shifts by 1/q of a wavelength with each
period of the AC-drive.
While Eq. (19) treats θ as single macroscopic variable,
in the experiment there are spatial fluctuations which
can be accounted for by considering a 2D or 3D array
of θ(r) coupled through an elastic stiffness. (Middleton
et al., 1992) showed theoretically that the subharmonic
response remains robust in this many-body setting. In
fact, in the overdamped regime with a purely sinusoidal
pinning potential, subharmonic responses are only found
when treating the problem as many-body one.
The phenomenological equation of motion [Eq. (19)],
which predicts perfect SτB, also neglects the effect of
thermal fluctuations that are of course present in experiments such as Fig. (11). As discussed in (Thorne et al.,
1987a,b), a careful examination of the experimental I-V
curves reveals that some (but not all) of the subharmonic
plateaus are rounded-out in a sample dependent fashion.
Complementary to this, the spectral distribution I(ω) (or
V (ω) in current biased mode) shows peaks at ω =
p
q
ωD
with finite width, rather than perfect Bragg peaks. This
broadening is attributed to a distribution of velocities
23
∂tθ throughout the sample, which, in the language of
time-crystalline order, implies the absence of perfect SτB.
Indeed, numerical simulations of driven 1D CDWs confirm that finite temperature broadens the plateaus (Mali
et al., 2012). Unfortunately, owing to thermal gradients
generated due to Ohmic heating, AC-driven CDWs do
not appear to be particularly well suited for quantitatively investigating the temperature dependence of the
broadening at low T (see e.g. discussions in Sec. V.A).
Mathematically equivalent physics is found in the AC
Josephson effect (recall related discussions in Sec. I). In
the McCumber model (McCumber, 1968) for a resistively
and capacitively shunted Josephson junction (RCSJ), the
superconducting phase difference φ across a Josephson
junction obeys the equation of motion
ω
−2
p φ¨ + ω
−1
c φ˙ + sin φ = I(t)/Ic (20)
where ωp ≡
p
2Ic/C, ωc ≡ 2IcRN , and V /RN = φ/˙ 2RN
is the normal current across the junction; here, C is the
capacitance, I is the current across the Josephson junction, Ic is the current, and RN is the normal resistance.
The situation considered in Sec. I occurs in experiments
in which the junction is under-damped. The DC current
is carried entirely by normal quasiparticles, IDC = In,
satisfying IDC /Ic = ω
−1
c φ˙ or, simply, IDC = V /RN . An
AC supercurrent flows in response to the voltage drop
across the junction, IAC (t)/Ic = sin(2IDC RN t). However, in this under-damped regime, the I − V curve is
hysteretic, and there is a branch in which the voltage
drop across the junction is zero so long as the DC current is less than the critical current: IDC = Ic sin φ. This
vertical step in the IV curve is followed by a plateau at
I = Ic from V = 0 to V = IcRN where it rejoins the
other branch.
Returning to the general case of Eq. (20), we note
that this equation of motion is formally equivalent to the
CDW [Eq. (19)], and by analogy one also expects steps
in the I-V curve when the AC component of the current,
I(t) = Idc + Iac cos(ωDt), is commensurate with rational
harmonics of the DC voltage, ωJ = hφ˙i = 2eVdc. (The
vertical step in the superconducting branch of the hysteretic I − V curve in the underdamped case is a trivial
version of such a step.) These “Shapiro steps” were first
observed at integer harmonics in single Josephson junctions (Shapiro, 1963). Later experiments (Benz et al.,
1990; Lee et al., 1991) on arrays of Josephson junctions
revealed subharmonic Shapiro steps.
C. Ergodicity in open systems
At time scales t > e∆/kBT
, an activated time crystal
loses memory of the initial condition which distinguishes
between the m-cycles of the SτB oscillation: its dynamics are ultimately ergodic. Earlier in this Colloquium,
ergodicity was introduced as a property of a measurepreserving deterministic system. The precise definition
works differently in the stochastic case, but intuitively,
still captures whether a system inevitably “forgets” its
initial condition. We direct the interested reader to
(Gielis and MacKay, 2000; Gray, 2001) for a discussion
of the technical aspects required to make the definitions
precise in the thermodynamic limit.
In the stochastic setting, a probability distribution ρs
is an “invariant measure” of the dynamics if it is a fixed
point of the stochastic update, Φ[ρs] = ρs, i.e. it is a
steady-state distribution. A stochastic system is said
to be ergodic if two properties hold: (1) the dynamics
have a unique steady state ρs and (2) the long-time behavior of any initial state relaxes to this steady state,
limt→∞ ρ(t) = ρs. As in the closed, deterministic case,
SτB in the sense of Eq. (3) requires that Φ is non-ergodic.
Otherwise, at long times, the m-possible orbits become
indistinguishable and any oscillations will decay.
Instead, a SτB phase will exhibit so-called “asymptotic
periodicity”(Lasota et al., 1984; Losson and Mackey,
1996). At long times the distribution relaxes to a convex
combination of m locally-distinguishable distributions
ρp, ρ(t) →
Pm
p=1 αp ρp+t which are cyclically permuted
under the evolution Φ[ρp] = ρp+1 (with ρp+m = ρp).
While ρs =
1
m
P
p
ρp is a unique steady state, in the
generic case where the αp are unequal ρ(t) will continue
to oscillate so that the limit limt→∞ ρ(t) = ρs fails to
exist 3
.
The existence of true SτB in open dynamical systems
thus hinges on a far more fundamental question: can
a locally interacting stochastic system generically break
ergodicity? This line of questioning has a deep history in
the fields of non-linear dynamics, mathematical physics,
and computer science. The answer is intimately related
to the stability of phase coexistence and phase transitions
in stochastic systems.
We can illustrate the ideas at play by stripping away
the complexity of Hamiltonian dynamics and instead considering a classical spin system. For specificity we start in
equilibrium with a classical Ising model HI
[{σ}]. While
HI
itself does not define any dynamics, we may define
a “kinetic Ising model,” such as Glauber or HastingMetropolis rules, which update the spin configuration
σ → σ
0 according to a local conditional probability
3
In a deterministic system, “ergodicity” governs the invariance
of Ces´aro sums, limτ→∞
1
τ
Pτ
t=1 O(Φ(t)
(x)). In this case, SτB
implies that the m-fold iterated map Φ(m)
is not ergodic, but
the map Φ itself generally is ergodic (though it is not mixing).
In the stochastic case, however, ergodicity is usually defined to
imply the stronger form of convergence limτ→∞ = ρs, rather
than limτ→∞
1
τ
Pτ
t=1 Φ(t)
[ρ0] = ρs. By this definition, Φ itself is non-ergodic. While the steady state ρs = 1
m
Pm
p=1 ρp
is unique, and one has limτ→∞
1
τ
Pτ
t=1 Φ(t)
[ρ0] = ρs, the limit
limτ→∞ ρ(t) does not exist.
24
Φ(σ
0
|σ) which obeys detailed balance with respect to
HI
. Detailed balance ensures that the distribution ρs =
e
−βH/Z is a steady state. On a finite system at T > 0,
standard results guarantee that ρs is the unique steady
state with a finite relaxation time, so the process is ergodic (Feller, 1957). However, the thermodynamic limit
leads to richer possibilities. When h = 0 and T is below the critical Ising temperature (e.g., when tuned to
a first-order phase transition), the phase coexistence of
the two magnetized phases implies the existence of two
steady states, ρ(σ)+ = ρ(−σ)−, and the dynamics are
not ergodic. However, for any finite h phase coexistence
is lost and the steady state is unique. This illustrates
a general principle in equilibrium: ergodicity-breaking
requires tuning one or more parameters to a first-order
phase transition, and in this sense is fine-tuned (or requires a symmetry beyond time-translation invariance).
We note that one route around this equilibrium nogo is to consider a spin Hamiltonian with power-law interaction of sufficiently slow fall-off, so that the energy
penalty for domain walls can be made to grow faster than
the extensive energy of the symmetry-breaking external
field (Liggett, 2012). Or, taking this to the extreme, by
considering models with all-to-all couplings in the spirit
of a mean-field Hamiltonian, so that locality is lost entirely (Lyu et al., 2020; Morita and Kaneko, 2006; Pizzi
et al., 2021b; Russomanno et al., 2017; Yang and Cai,
2021). However, such models are not local in the usual
sense: their thermodynamic properties are not extensive
in system size, among other anomalies. So, while such
models can be used as the basis for stabilizing even continuous SτB (Kozin and Kyriienko, 2019), the starting
point is rather different than the usual notion of locality
implied in the classification of phases.
D. Probabilistic cellular automata
Moving beyond equilibrium, one can consider more
general local Markov updates Φ(σ
0
|σ) of a discrete spin
system without reference to any particular H. Such
models are a type of probabilistic cellular automata
(PCA)(Dobruvsin et al., 1990); the continuous-time generalization of PCAs are dubbed “interacting particle systems” (Liggett, 2012). One particularly convenient way
to obtain a PCA is to start with a deterministic cellular
automata (CA) (Gutowitz, 1991) defined by a local update rule σ → ΦCA(σ), and then follow each CA update
with random spin flips at an “error rate” ε. For Markovian errors we then obtain a Markov process which is a
perturbation of the deterministic CA, Φ = Φε ◦ ΦCA (we
note that mathematical results on PCA are even more
general, allowing for non-Markovian errors). Such models have been of interest to the theoretical computer science community because CA are Turing complete, so the
study of the possible generic behaviors of a PCA have
implications for the generic behaviors obtainable by a
classical computer perturbed by errors: e.g. Can reliable
systems emerge from unreliable components (Von Neumann, 1952)? For a review of these connections between
theoretical computer science and more familiar notions
in non-equilibrium statistical physics, we refer the interested reader to (Gray, 2001).
From the perspective of time crystals, the relevant
question becomes the following: Do there exist CA which
remain non-ergodic for generic small perturbations Φε?
And if so, might such a CA be the basis for spontaneous time translation symmetry breaking? These questions were answered in the affirmative in (Toom, 1980)
and (Bennett et al., 1990) Before diving into the first
question, we can sketch Bennett’s answer to the second. Suppose there does exist a local, non-ergodic CA
ΦCA with m-distinct steady states. For the simplicity of
discussion, we further assume that these states are exchanged by a Zm symmetry, but (unlike a kinetic Ising
or Potts model) we assume the non-ergodicity is stable
to generic (possibly Zm breaking!) errors. We can then
define a rotating version of the CA by composing ΦCA
with the action of Zm, Φ2π
m CA ≡ G2π/mΦCA. By construction, Φm
CA = Φm2π
m CA; thus, if ΦCA is proven to be
stably non-ergodic, Φ2π
m CA inherits this property and by
construction exhibits the “asymptotic periodicity” of a
time-crystal, cycling through the m-fixed steady states
of ΦCA.
A particularly important point to emphasize is that
(while convenient) it is not necessary to assume that ΦCA
exhibits a Zm symmetry for stability. Indeed, if the nonergodicity of ΦCA is stable to Zm-breaking perturbations,
one could just as well have started out with a perturbed
version of ΦCA which breaks the Zm symmetry. The construction thus satisfies the important conceptual requirement that SτBdoes not depend on any further internal
symmetries.
Returning to the first question, the possibility of a local and generically non-ergodic PCA was a long-standing
question for several decades (Dobruvsin et al., 1990;
Lebowitz et al., 1990; Toom, 1995) finally answered in
the affirmative in the groundbreaking work of (Toom,
1980).
E. An absolutely stable open time-crystal: the π-Toom
model
The Toom CA is a 2D binary spin model with a
remarkably simple “north-east corner” (NEC) majority rule, defined as follows (Toom, 1980; ?). At each
step, each spin follows a majority vote amongst itself
and its two north and east neighbors: σx,y(t + 1) =
maj(σx,y, σx+1,y, σx,y+1). This is a seemingly innocuous
modification of the T = 0 nearest-neighbor kinetic Ising
rule, in which each spin would follow a vote amongst its
YSICAL REVIEW LETTERS 12 AUGUST 1985
25
0—
-1 I
0 Amplitude .2
FIG. 1. Phase diagram of the NEC system, for noise
parameters p and q, with amplitude =p + q and bias = (p —q)/(p+ q).
(demarcated 1 I I
rge islands of V)
s shrink. A lg
or the vertical lQ two tion of noise phase
. Other runs region ep = q yieldnent describse amplitude
model differs
nhaving synary runs in
ns are updata fully asynatively similar phase diagram. We also explored an analytically solvable
e, based on the recurrence relation
m)2(1+m)+3(1 —q)(1 —m)(1+ m) + (1—q)(1+ m) ]/4,
t+1 as a function of that at time t. Here, too, the phase diagram was
ble zone, and the critical exponents were —, (for the two-phase region
iltonian, and its free energy. We now—review the construction of an
n model for an arbitrary (in general irreversible) d-dimensional CA, '2
estable phases over a set of finite measure in the parameter space of the
X(1), . . . , X(t) of a d-dimensional CA can be viewed as configurations
eboundary fixed at X(0), the initial state of the CA. The probability
ry may be expressed as the product
P(X(t)/X(t 1)), —
ditional probability for the CA to be in state X(l+ I) at time t+ I given )/X(i) )],
ar form of a Boltzmann factor (taking kT = 1):
XH(X (i + 1),X(i)), =0
Hamiltonian
es. All propas canonicalonal system
dimensional
s free energy
initial condiws from the
ach X(i), the
must be 1), dimensional
namic limit
system is a
ystem; theretable phases,
Hamiltonian
ether X(0),
! X(1), etc., represent time steps of a synchronous
model, or discrete-time snapshots of an asynchronous
(master equation) model evolving in continuous time.
However, in the synchronous case, because transitions
at all sites in the same time slice are independent, the
equivalent Hamiltonian is of a generalized Ising form,
being a sum of local terms H(y, x) = —inP(y/x), where P(y/x) is the conditional probability that a site
will be in state y at time t+ 1, given that its neighborhood was in state x at time t. The normalization constraint, viz. , that for each x, the sum over y of P(y/x) be 1, restricts the GIM to a lower-dimensional surface
in the parameter space of its coupling constants, on
which the free energy is zero.
In the case of metastable phases the (d + 1)- dimensional free energy per space-time site is not 0
but —ln(1 —I ) =I, where I is the nucleation rate
659
FIG. 12 Phase diagram of the Toom model, adapted from
(Bennett and Grinstein, 1985). After each CA update, spins
randomly flip up or down with rate εp, εq respectively, with
“bias” (εp − εq)/(εp + εq) and “amplitude” εp + εq. Within
the two-phase region, there are two distinct steady-state distributions and the dynamics are not ergodic. Unlike the Ising
model, the system can thus “remember” one bit of information even in the presence of biased noise.
four {north, east, south, west} neighbors. Note, however,
that due to the spatial asymmetry, the Toom rule cannot
be understood as minimizing the energy of any Hamiltonian, and does not obey detailed balance (Grinstein
et al., 1985). This asymmetry ensures that if an island of
the minority spin nucleates, the NEC-rule will cause the
island to shrink linearly in time from the NE-direction
inward. This is far faster than the Ising model, where
the thermodynamic force on a domain wall depends on
its local curvature, and hence decays with the size of the
island (Bennett and Grinstein, 1985).
The Toom PCA is then obtained by perturbing with
biased errors in which, for example, spins flip up with
error rate εp, and down with error rate εq. The bias
b = (εp − εq)/(εp + εq) breaks the Ising symmetry. Remarkably, there is nevertheless a finite volume in {εp, εq}-
space in which two magnetized steady states persist despite the bias that prefers one over the other (Fig. 12).
Rigorous results prove that the ergodicity breaking is
robust to essentially any sufficiently small perturbation
— even a spatio-temporally correlated one, or a noise
distribution which is not itself time-translation invariant (Berman and Simon, 1988; Gacs, 2021; Toom, 1980).
We note that this last point distinguishes the “absolute
stability” of the open system π-Toom time crystal (to
be defined in the next sentence) from its closed system
counterparts (i.e. Sec. IV), where noise that breaks the
underlying discrete time translation symmetry would immediately destroy the time crystal.
With Toom having done the difficult part, the π-Toom
model is then defined as the anti-majority NEC rule
σx,y(t+ 1) = anti-maj(σx,y, σx+1,y, σx,y+1). The π-Toom
model is a time-crystal, which is stable to arbitrary perturbations. Interestingly, the SτB of the π-Toom, model
was already pointed out over two decades ago in (Bennett et al., 1990), and later in Gielis and MacKay, 2000,
where it was referred to as an example of a “type-G phase
transition.”
While the original Toom model exhibits m = 2 steady
states, and hence is the basis for period m = 2 SτB, it
generalizes to any m > 2 (Bennett et al., 1990). Furthermore Toom-like models exist in all dimensions D > 1,
simply by stacking the 2D version. In fact, an extension
in D = 3 provides the basis for error-corrected classical
computing (G´acs and Reif, 1988). The existence of stable
ergodicity breaking in 1D PCAs was only shown more recently by G´acs, G´acs, 2001. Taken together, PCAs support absolutely stable SτB of any period m ≥ 2 in all
dimensions D ≥ 1.
Is the full error-correcting capability of the Toom and
G´acs models really necessary for stable SτB? For example, in the construction Φ2π
m CA ≡ G2π/mΦCA we may
instead take ΦCA to be the kinetic Ising model or its
generalization to Zm. The ferromagnetic interactions of
the Ising model are a mild form of error correction in that
they cause minority islands to shrink due surface tension.
However, (Bennett et al., 1990) argued that this equilibrium form of error correction is insufficient for stabilizing
m > 2 SτB.
The reason is that for m > 2, the chirality of the
periodic evolution between steady states n → n + 1
mod m implies that there is no symmetry which forbids
a stochastic force per unit length from acting on a domain wall between regions of n and n + 1 - type steady
states (e.g. favoring n to grow at the expense of n + 1
mod m). Such a force is thus generic, and will drive minority droplets to nucleate and grow. This force is counteracted by the surface tension of the ferromagnetism,
which, however, decays with the local curvature. Thus
the former force will always win out for sufficiently large
droplets, causing minority droplets to proliferate and destroy SτB at long times. The Toom model escapes this
reasoning because its error-correction effectively exerts a
force on domain walls which is independent of their curvature, and can thus shrink minority droplets of any size.
(Bennett and Grinstein, 1985)
However, the m = 2 case is an exception because there
is no handedness to the periodic evolution. Even if there
is a force which favors (say) type n = 0 over n = 1, because the domains effectively switch type at each step,
the net force on a domain wall averages to zero over one
period, and islands can thus be shrunk via ferromagnetic
surface tension (Bennett et al., 1990). This implies the
binary-spin π-Ising model can support SτB below the
Ising critical temperature, as was recently studied in detail (Gambetta et al., 2019a).
It is interesting to contrast this discussion with the
classical activated time crystal of Sec.V.A, which was not
stable against the proliferation of minority islands even
though m = 2. To see why, recall that the emergent
Ising degree of freedom was effectively embedded into a
larger continuous state space, e.g. σ = sgn(sin(Q)). A
domain wall between σ = 1, −1 could thus be of two types
depending on whether Q wound clockwise or counter-
26
clockwise. Because this handedness is preserved under
the oscillation Q → Q + π, there is no symmetry which
forbids a domain wall from experiencing a net force which
does not average to zero over m = 2 periods, even while
the identities of the domains themselves are exchanged.
Does this imply that if the binary-spin π-Ising model is
embedded into a model with additional degrees of freedom, the SτB may not be generically stable? Or instead, may there be a parameter regime of models like the
Langevin-driven parametric oscillator arrays (12) which
exhibit true, rather than activated SτB? Only time will
tell.
F. Open Hamiltonian and quantum dynamics
While we have discussed the existence of stable timecrystals in the stripped-down setting of a PCA (Sec. V.D
and Sec. V.E), our original microscopic starting point
(Sec. V) was the periodically driven Langevin equation,
or its quantum analog, the Lindblad equation. An intriguing open question is the following: Do the rigorous results on SτB in probabilistic cellular automata
translate to these settings? Since PCA are motivated
as a coarse-grained description of the Hamiltonian world
around us, it certainly tempting to speculate that they
do. Two recent studies have shown how the π-Toom
model can be embedded into classical Langevin (Zhuang
et al., 2021) or quantum Lindblad (McGinley et al., 2021)
dynamics, and in both cases there is strong numerical
evidence for true SτB. However, there is not yet a fully
rigorous proof as in Toom and G´acs work. While Toomlike stability for a continuous-time version of a PCA was
proved in (G´acs, 2001), the state space in that model is
discrete.
As we will discuss in the outlook, the answer to this
question is a special case of a deeper one: Is errorcorrected computing physically realizable in this universe?
VI. OUTLOOK AND FUTURE DIRECTIONS
A. New venues for time crystals
In Sec. III.C of this Colloquium, we introduced the
mantra: Where there is ergodicity breaking, there will be
time-crystals. This naturally suggests that new developments in the ergodicity breaking of many-body systems
— ranging from Hilbert space fragmentation (Sala et al.,
2020; Yang et al., 2020) and shattering (Khemani et al.,
2020) to quantum scars (Serbyn et al., 2021; Turner et al.,
2018a) and Stark localization (Doggen et al., 2021; van
Nieuwenburg et al., 2019; Schulz et al., 2019) — represents fertile ground for exploring novel formulations of
time-crystalline order.
1. Quantum many-body scars
Interacting quantum systems can exhibit a weak breakdown of thermalization, where certain initial conditions
exhibit persistent many-body revivals in time (Bernien
et al., 2017; Turner et al., 2018b). This phenomenon,
dubbed quantum many-body scars, is associated with
the presence of anomalous, non-thermal eigenstates; we
direct the interested reader to a recent review on the
topic (Serbyn et al., 2021). From the perspective of time
crystalline order, the presence of scar states can cause
the system to undergo periodic entanglement and disentanglement cycles following a quench (Ho et al., 2019;
Michailidis et al., 2020; Serbyn et al., 2021). In practice,
however, quantum many-body scar states are quite fragile since they rely upon the existence of a dynamically
disconnected subspace of non-thermalizing eigenstates;
indeed, the presence of generic interactions is expected
to eventually lead to thermalization (Lin et al., 2020).
The connection between quantum many-body scars
and time-crystalline behavior has recently been explored
in a Rydberg-based quantum simulation platform (Bluvstein et al., 2021; Maskara et al., 2021). In particular,
the experiments observed that the coherent revivals associated with quantum many-body scars could be stabilized by additional periodic driving. This periodic driving leads to both an increase in the lifetime of the scarred
oscillations as well as the emergence of a period-doubled,
subharmonic response. While reminiscent of prethermal
time crystalline order (Sec. IV.D), we note two important differences. First, the experiments are performed in
a regime where the driving frequency is of similar order as
the local energy scales of the many-body system. Second,
the subharmonic response exists only for N´eel-like initial states (associated with the quantum scars) (Maskara
et al., 2021). Looking forward, a number of doors are
opened by the possibility that periodic driving can enhance the stability of non-ergodic dynamics. In addition
to novel settings for observing time crystalline order, the
ability to parametrically control the lifetime of such order
could also lead to potential applications in areas such as
quantum metrology and quantum information science.
2. Stark time crystals
In the presence of an electric field, the wavefunction
of electrons in a material are localized to a region whose
size decreases as the field increases. In the absence of
interactions, this phenomenon, which arises without disorder, is known as Wannier-Stark localization (Wannier,
1959). Recent theoretical and experimental investigations have explored whether such localization can persist in the presence of many-body interactions, leading
to Stark MBL (Guo et al., 2020; Morong et al., 2021;
Scherg et al., 2021; Schulz et al., 2019).
27
(Kshetrimayum et al., 2020) discuss the possibility of
discrete time crystals protected from Floquet heating by
Stark many-body localization. They probe the existence
of a Stark time crystal using numerical simulations of a
one-dimensional spin chain; focusing on two specific initial states (i.e. the ferromagnetic and anti-ferromagnetic
states), (Kshetrimayum et al., 2020) observe that for a
sufficiently strong linear potential, the states exhibit time
crystalline order, which seems to be robust to π-pulse
imperfections (recall discussions from Sec. ??). However, when differences in the linear potential coincide
with integer multiples of the drive frequency, they observe the coherent self-destruction of time-crystalline behavior. An advantage of the clean, disorder-free setting,
is that one can imagine the possibility of order that spontaneously breaks both spatial and time translation symmetries. This theme has been studied in a number of
contexts (Smits et al., 2018; Tr¨ager et al., 2021; Zlabys ˇ
et al., 2021) and remains an active area of exploration.
B. Prethermalization beyond Floquet quantum systems
1. Classical prethermal discrete time crystals
In Sec. IV.D, we focused our attention on prethermal
time crystals in closed (i.e. unitarily evolving) quantum
systems. However, as previously discussed, one of the
central features of Floquet prethermalization—i.e. exponentially slow heating—is also expected to occur in classical many-body systems (Hodson and Jarzynski, 2021;
Howell et al., 2019; Mori, 2018). This immediately begs
the question: Can such systems also host prethermal time
crystals (Hodson and Jarzynski, 2021; Howell et al., 2019;
Mori, 2018; Pizzi et al., 2021c; Ye et al., 2021)?
Recent work by Ye et al., 2021 and Pizzi et al., 2021c
answer this question in the affirmative. A practical advantage of the generalization to classical systems, is that
it immediately enables the study of PDTCs in dimensions, d > 1. For example, Ye et al., 2021 study a nearneighbor-interacting classical Floquet spin model on the
square lattice. Although the original Floquet evolution
does not exhibit any symmetries, Heff exhibits an emergent Z2 Ising symmetry. Unlike in the one dimensional
case discussed in Sec. IV.D.2, in two dimensions, this
Ising symmetry can be broken at finite temperatures.
2. Higher-M discrete time crystals
In both the quantum and classical settings, the emergent symmetry in Heff is not restricted to just a Z2 symmetry and different subharmonic PDTCs (i.e. beyond period doubling) can be realized (Giergiel et al., 2018, 2020;
Pizzi et al., 2021a; Surace et al., 2019). The simplest
approach to doing this is to utilize a Floquet evolution
where the “π-pulse” (see e.g. the discussion following
τ˜
z
i ≔ Pð0Þτz
iPð0Þ†, which is localized near site i. Under
“reverse evolution” defined as
τ˜
z
iðtÞR ¼ UðtÞτ˜
z
iUðtÞ†
; ð8Þ
we obtain, using Eq. (6) and ½τz
i ;D% ¼ 0, that
τ˜
z
iðtÞR ≈ PðtÞe−itDτz
i eitDPðtÞ† ¼ PðtÞτz
iPðtÞ†: ð9Þ
This means that the motion of the τ˜
z
iðtÞR is time quasiperiodic, which in turn implies that there is an infinite
sequence in time whereby the operator returns arbitrarily
close (but never exactly) to the initial operator τ˜
z
i. Why
should the reverse evolution of the dressed l-bit τ˜
z
i be a
useful concept? Consider the forward Heisenberg time
evolution of an operator Oi localized near site i via OiðtÞ ≔
UðtÞ†OiUðtÞ and ask how this operator spreads over time in
space. In an ergodic system, we expect that any local
operator spreads generically ballistically, or diffusively at
the slowest. In our present case, computing the overlap of
OiðtÞ with the localized dressed l-bit τ˜
z
i ,
TrðOiðtÞτ˜
z
iÞ ¼ TrðOiτ˜
z
iðtÞRÞ; ð10Þ
reveals that this overlap varies quasiperiodically in time
rather than decaying to zero. We can interpret this as the
statement tlocalized nWhat welocalizationMBL,” alththe timescaquasiperiodperhaps evfuture worIn thisphases of mabove: prelived) quasIII. EMBYHavingoutlined thanalyze whthese systewhere a dirThis proceFloquet encontrol intethe groundis generatefrom thoseHowevehigh-frequlong-time cible in soequilibriumis effectivesignificanttion. Preciunitary fratime-evoluthe identityare inherenregime.
In ordertwisted higFloquet syperiodicallthe contextof matter cof TTSs intime-translallows us ta simplercompared tin Sec. III translationlimit in quFIG. 2. Prethermalization in quasiperiodically driven systems at
high frequencies. Shown is a cartoon of the dynamics of a generic
traceless local observable hOðtÞi under time evolution by Eq. (6).
There are three regimes. First, a brief transient regime, where the
local observable relaxes on a short timescale tr ∼ 1=J, where J is
the local energy scale of the system. Second, a prethermalization
regime, where the system has locally equilibrated to a thermal
ensemble of an effective static Hamiltonian D, when viewed in
the rotating frame defined by PðtÞ. The evolution hOðtÞi in the
laboratory frame shows a plateau around the prethermal value
(black dashed line), with small time-quasiperiodic oscillations of
amplitude of ∼J=ω (red dashed lines); here, ω ¼ jωj is the norm
of driving frequencies. This regime lasts up to the long heating
time t& ∼ exp½Cðω=JÞ1=ðmþϵÞ
%. Third, a final featureless infinitetemperature state, reached after the system has fully heated. The
inset shows a zoom-in on the orange-shaded region in the
prethermal plateau.
ELSE, HO, and DUMITRESCU021032-6
1
Z Tr[OeHeff ]
Prethermal regime
1
Local Observable hO(t)i FIG. 13 Schematic depiction of a prethermal time quasicrystal emerging from a quasiperiodically driven quantum system. During the prethermal regime, local observables exhibit
discrete time quasicrystalline order, which ultimately melts
at late times as the system Floquet heats to a featureless
infinite-temperature state. Figure adapted from (Else et al.,
2020a).
Eq. 14) is adjusted to be close to a π
M -pulse. In certain scenarios, this choice naturally leads to an effective
Hamiltonian, Heff, which exhibits a ZM symmetry (Pizzi
et al., 2021c). When this ZM symmetry is spontaneously
broken, the system will oscillate at a subharmonic frequency ∼ ωD/M throughout the prethermal regime. Using this strategy, Pizzi et al., 2021c construct a “phase
diagram” for an ωD/4 PDTC in a three dimensional classical spin system.
When one utilizes a fractional M in the strategy above,
the dynamics can be even richer than the integer case.
Indeed, (Pizzi et al., 2021a) explored this scenario in the
presence of long-range interactions (Huang et al., 2018;
Kozin and Kyriienko, 2019; Russomanno et al., 2017),
observing signatures of PDTC order at a variety of fractional frequencies.
3. Prethermal time quasi-crystals
Building upon generalizations to higher-M PDTCs
and fractional PDTCs (Matus and Sacha, 2019; Pizzi
et al., 2021a,c; Ye et al., 2021), a natural question to
ask is whether there can be non-trivial phases of matter in isolated many-body systems that are driven in
a way that is not periodic in time. The focus of this
outlook subsection is on the closed system, prethermal
setting (Fig. 1) where a periodic drive is replaced by
a quasiperiodic drive (Crowley et al., 2019; Gommers
et al., 2006; Ringot et al., 2000). Recent work has shown
that such systems can host prethermal quasiperiodicallydriven phases of matter, and in particular can give rise
to discrete time quasi-crystals (Dumitrescu et al., 2018;
Else et al., 2020a).
Before jumping in however, we note that related phenomena have been explored in non-linear dissipative dy-
28
namical systems (see e.g. the coupled map lattice discussions in Sec. II.A) driven at two incommensurate frequencies (Ding et al., 1989; Flicker, 2018; Held and Jeffries,
1986; Romeiras and Ott, 1987; Sethna and Siggia, 1984).
The spectral content of a periodic drive contains peaks
only at a single drive frequency, ωD, and its harmonics
nωD, for integer n. By contrast, the spectral content of a
quasiperiodic drive has peaks at integer linear combinations: n1ω1 + n2ω2 + · · · + nmωm, for some m > 1 number of incommensurate frequencies, {ω1, · · · , ωm}. As in
Sec. IV.D, in order to discuss prethermal phases, it is
necessary for the system to exhibit slow-heating (i.e. energy absorption) from the drive. For quasiperiodic driving, this is strictly more challenging than the original
Floquet setting, since the drive is (technically) able to
supply energy in arbitrary units. Nevertheless, an analogous slow-heating result was rigorously proven by Else
et al., 2020a. Before heating occurs (Fig. 13), the dynamics of the quasiperiodically driven system are wellapproximated (in a rotating frame) by an effective static
Hamiltonian (in direct analogy to Sec. IV.D and Eqn. 16).
In order to discuss the possibility of prethermal time
quasicrystals (which are stable during the prethermal
time-scale, t < t∗), Else et al., 2020a begin by defining what an “order parameter” for such a phase would
look like. The subtlety is that a quasiperiodically driven
system does not, strictly speaking, have any remaining
time-translation symmetry to break. However, such a
system can still exhibit a well-defined notion of a fractional or subharmonic frequency response (Fig. 13). In
particular, an observable can respond in a quasiperiodic
manner with base frequencies: {ωe1, · · · , ωen}. When the
ωej are not harmonics of the original driving frequencies,
then the system is said to exhibit a fractional frequency
response and discrete time quasicrystalline order (Else
et al., 2020a). Connecting to our previous discussions
about emergent symmetries in Heff, one can think of the
discrete time quasicrystal as emerging from the spontaneous breaking of a different finite Abelian group symmetry (i.e. which replaces the ZM symmetry discussed in
Secs. III.B.2, VI.B.1).
Finally, let us end this outlook subsection by pointing
the reader to a number of related directions that fall outside the prethermal context. Many of these connect to
the idea of quasiperiodic pattern formation in parametrically driven systems. For example, in the context of twofrequency forcing, even when the frequencies are commensurate (implying that they do not exhibit a quasiperiodic response in time), in certain scenarios, one can realize stable Faraday-wave patterns that are analogous to
a two-dimensional quasicrystal (Besson et al., 1996; Edwards and Fauve, 1993; Silber et al., 2000). Various incarnations of a quasiperiodic response in time have also
been explored in both theoretical proposals and experiments on cold atomic systems (Autti et al., 2018; Chinzei
and Ikeda, 2020; Giergiel et al., 2019, 2018; Pizzi et al.,
2019). As an example, (Giergiel et al., 2019) explore the
dynamics of an ultra-cold atomic ensemble bouncing between two orthogonal harmonically oscillating mirrors.
By tuning the bare frequencies of the unperturbed particle motion, the system can reproduce fragments of the Fibonacci sequence encoded via the bounces of the atomic
ensemble off of the two mirrors.
C. Applications: from metrology to quantum information
benchmarking
The periodic control underlying the discrete time crystal is, more generally, an indispensable tool in the context of nuclear magnetic resonance spectroscopy (Bloembergen et al., 1948, 1947; Waugh et al., 1968), quantum information science (Biercuk et al., 2009; Khodjasteh and Lidar, 2005), and AMO-based quantum simulation (Bloch et al., 2012; Goldman et al., 2014). Building upon this connection, Choi et al., 2017b explored
the possibility of engineering a Floquet system, where
quasienergy gaps can protect entangled states from static
perturbations, while still ensuring their sensitivity to an
oscillating signal. In some sense, this idea can be understood as a generalization of spin echo spectroscopy,
which utilizes many-body states; it is also related to the
conventional concept of using phases of matter with spontaneously broken symmetries for sensing (Bennett et al.,
2020; Fr´erot and Roscilde, 2018).
Choi et al., 2017b investigated the use of a timecrystalline Floquet sequence to stabilize Schrodinger-cat
states that are typically extremely fragile against local
perturbations; they analyze a technique that allows for
the enhancement of metrological bandwidth, while maintaining the sensitivity and discuss an example in the context of the precision measurement of AC magnetic fields.
More recently, these ideas have also inspired new manybody driving protocols aimed at circumventing the socalled interaction limit for quantum sensing (Zhou et al.,
2020).
Beyond metrology, the fact that signatures of time
crystalline order have been observed in a diverse array of
physical platforms (see e.g. Secs. IV.C.1, IV.C.2, IV.C.3),
suggests the possibility of cross platform benchmarking for the performance of near term quantum devices (Preskill, 2018). This idea builds on the more
general thread that exploring non-equilibrium dynamical
phenomena may represent a particularly natural strategy for verifying and validating noisy intermediate-scale
quantum technology. Finally, suggestions for utilizing
time crystalline order as a frequency standard or for
beyond-SQL (standard quantum limit) quantum sensing
have also been discussed (Lyu et al., 2020), although explorations along this direction remain relatively nascent.
29
D. Concluding Remarks
As we have seen in this Colloquium, recent evidence
points to (at least) two venues where infinitely-longlived time crystals can exist: (i) SτB which is stable
to time-translation invariant perturbations can occur in
periodically-driven closed 1D quantum systems in the
presence of strong disorder (Sec. IV.B) and (ii) SτB
which is stable to arbitrary perturbations can occur in
periodically-driven D ≥ 1 open systems, such as the
π-Toom model, whose dynamics effectively implement a
form of error correction (Sec. V.E). These two flavors of
time crystals evade ergodicity by vastly different means,
either by strongly localizing the degrees of freedom or by
actively shrinking potentially ergodicity-generating fluctuations. Between these two extremes lie two regimes
of time-crystalline behavior that are exponentially longlived: prethermal time crystals in closed systems (both
classical and quantum) and activated time crystals in
open systems. Although ergodicity is deferred in both
cases, it is inevitable in the long run (Palmer, 1982; Petersen, 1989; Walters, 2000).
The possibility of SτB in driven open systems can be
understood as one consequence of a more radical form of
ergodicity breaking: fault-tolerant computation. There
is a long history of understanding computation as a fundamentally physical process, and the subsequent constraints which arise from thermodynamics: “Computers may be thought of as engines for transforming free
energy into waste heat and mathematical work” (???).
In this point of view, a time-crystal can be understood
as a physical realization of a simple computer program:
“while true, apply a global NOT-gate.” If the program
can execute perfectly despite faulty (noisy) gates, and
with a physical implementation that relies only on local
interactions, the execution of such a program can be understood as a non-equilibrium “phase of matter,” and the
error threshold for fault-tolerance as a non-equilibrium
phase transition into a time-crystalline phase.
The work of (G´acs, 2001; G´acs and Reif, 1988) has
shown that fault-tolerant classical computation can indeed be realized as a locally-interacting autonomous process in the thermodynamic limit, and this work was later
used to prove that fault-tolerant quantum computing can
be as well (??). One could thus realize a time-crystalline
phase by repeatedly running the program “NOT” on such
an error-corrected computer, either quantum or classical. In this sense, the existence of time-crystals in open
systems is an elementary application of deeper results
regarding the physical realizability of error-correction in
autonomous, locally interacting systems.
One open question is to understand how the transition
from exponentially to infinitely long-lived time crystals
precisely occurs. Indeed, as disorder is increased in closed
1D quantum systems, one expects a sharp phase transition to occur from the prethermal discrete time crystal
(Sec. IV.D) to the Floquet-MBL discrete time crystal
(Sec. IV.B); one expects a similar transition from the
activated DTC to the Toom-type time crystal, as one
tunes a uniform anti-majority-vote rule toward the antimajority NEC rule.
One possibility is that the exponentially long-lived
time crystals’ lifetimes — e.g. scaling as ∼ AeωD/J in
the prethermal case (Sec. IV.D) or as ∼ Ae∆/T in the
activated case (recall that ∆ is the quasi-energy barrier
defined in Sec. V.A) — exhibit a diverging prefactor. For
example, as the transition is approached, A could diverge
as A ∼ |g − gc|
−y
, where g is the tuning parameter. An
alternate possibility is that the effective energy scale 1/J
or ∆ might diverge at the transition.
A second set of open questions is whether a direct transition is possible from a Floquet-MBL discrete time crystal to a π-Toom or G´acs-type time crystal (or something
continuously connected to it). To the authors of this
Colloquium, this possibility seems a bit unlikely since
such a transition would have to occur precisely when the
coupling to a bath is zero, where the system goes from
closed to open. On the other hand, a Floquet-MBL discrete time crystal is what we would create with a perfect quantum computer executing precisely the same set
of gates at each time step. Meanwhile, a π-Toom time
crystal is what we might create with a noisy but faulttolerant quantum computer in which error correction was
governed by a probabilistic cellular automaton. But since
the former could be simulated by the latter, one might
also logically expect them to be separated by no more
than a second-order phase transition at which the rate of
entropy production rises from zero with a discontinuous
derivative.
REFERENCES
Abanin, Dmitry, Wojciech De Roeck, Wen Wei Ho, and
Fran¸cois Huveneers (2017a), “A rigorous theory of manybody prethermalization for periodically driven and closed
quantum systems,” Communications in Mathematical
Physics 354 (3), 809–827.
Abanin, Dmitry A, Ehud Altman, Immanuel Bloch, and
Maksym Serbyn (2019), “Colloquium: Many-body localization, thermalization, and entanglement,” Reviews of Modern Physics 91 (2), 021001.
Abanin, Dmitry A, Wojciech De Roeck, Wen Wei Ho,
and Fran¸cois Huveneers (2017b), “Effective hamiltonians,
prethermalization, and slow energy absorption in periodically driven many-body systems,” Physical Review B
95 (1), 014112.
Abanin, Dmitry A, Wojciech De Roeck, and Fran¸cois Huveneers (2015), “Exponentially slow heating in periodically driven many-body systems,” Physical review letters
115 (25), 256803.
Abanin, Dmitry A, Wojciech De Roeck, and Fran¸cois Huveneers (2016), “Theory of many-body localization in periodically driven systems,” Annals of Physics 372, 1–11.
Abanin, Dmitry A, and Zlatko Papi´c (2017), “Recent progress
30
in many-body localization,” Annalen der Physik 529 (7),
1700169.
Abobeih, MH, J Randall, CE Bradley, HP Bartling,
MA Bakker, MJ Degen, M Markham, DJ Twitchen,
and TH Taminiau (2019), “Atomic-scale imaging of a
27-nuclear-spin cluster using a quantum sensor,” Nature
576 (7787), 411–415.
Albiez, Michael, Rudolf Gati, Jonas F¨olling, Stefan Hunsmann, Matteo Cristiani, and Markus K Oberthaler
(2005), “Direct observation of tunneling and nonlinear selftrapping in a single bosonic josephson junction,” Physical
review letters 95 (1), 010402.
Alekseev, Anton, Jin Dai, and Antti J Niemi (2020), “Provenance of classical hamiltonian time crystals,” Journal of
High Energy Physics 2020 (8), 1–21.
Arute, Frank, Kunal Arya, Ryan Babbush, Dave Bacon,
Joseph C Bardin, Rami Barends, Rupak Biswas, Sergio
Boixo, Fernando GSL Brandao, David A Buell, et al.
(2019), “Quantum supremacy using a programmable superconducting processor,” Nature 574 (7779), 505–510.
Autti, S, VB Eltsov, and GE Volovik (2018), “Observation of
a time quasicrystal and its transition to a superfluid time
crystal,” Physical review letters 120 (21), 215301.
Autti, Samuli, Petri J Heikkinen, Jere T M¨akinen, Grigori E Volovik, Vladislav V Zavjalov, and Vladimir B Eltsov
(2021), “Ac josephson effect between two superfluid time
crystals,” Nature Materials 20 (2), 171–174.
Benjamin, Thomas Brooke, and Fritz Joseph Ursell (1954),
“The stability of the plane free surface of a liquid in vertical periodic motion,” Proceedings of the Royal Society
of London. Series A. Mathematical and Physical Sciences
225 (1163), 505–515.
Bennett, Charles H, G. Grinstein, Yu He, C. Jayaprakash, and
David Mukamel (1990), “Stability of temporally periodic
states of classical many-body systems,” Phys. Rev. A 41,
1932–1935.
Bennett, Charles H, and Geoffrey Grinstein (1985), “Role of
irreversibility in stabilizing complex and nonergodic behavior in locally interacting discrete systems,” Physical review
letters 55 (7), 657.
Bennett, Robert, David Steinbrecht, Yaroslav Gorbachev,
and Stefan Yoshi Buhmann (2020), “Symmetry breaking
in a condensate of light and its use as a quantum sensor,”
Phys. Rev. Applied 13, 044031.
Benz, SP, MS Rzchowski, M Tinkham, and CJ Lobb (1990),
“Fractional giant shapiro steps and spatially correlated
phase motion in 2d josephson arrays,” Physical review letters 64 (6), 693.
Berges, J¨urgen, Sz Bors´anyi, and Christof Wetterich (2004),
“Prethermalization,” Physical review letters 93 (14),
142002.
Berman, Piotr, and J’anos Simon (1988), “Investigations of
fault-tolerant networks of computers,” in Proceedings of the
twentieth annual ACM symposium on Theory of computing,
pp. 66–77.
Bernien, Hannes, Sylvain Schwartz, Alexander Keesling,
Harry Levine, Ahmed Omran, Hannes Pichler, Soonwon
Choi, Alexander S Zibrov, Manuel Endres, Markus Greiner,
et al. (2017), “Probing many-body dynamics on a 51-atom
quantum simulator,” Nature 551 (7682), 579–584.
Besson, Thomas, W Stuart Edwards, and Laurette S Tuckerman (1996), “Two-frequency parametric excitation of surface waves,” Physical Review E 54 (1), 507.
Bialynicki-Birula, Iwo, Maciej Kali´nski, and JH Eberly
(1994), “Lagrange equilibrium points in celestial mechanics
and nonspreading wave packets for strongly driven rydberg
electrons,” Physical review letters 73 (13), 1777.
Biercuk, Michael J, Hermann Uys, Aaron P VanDevender,
Nobuyasu Shiga, Wayne M Itano, and John J Bollinger
(2009), “Optimized dynamical decoupling in a model quantum memory,” Nature 458 (7241), 996–1000.
Birkhoff, George D (1931), “Proof of the ergodic theorem,”
Proceedings of the National Academy of Sciences 17 (12),
656–660.
Birkhoff, George David (1927), Dynamical systems, Vol. 9
(American Mathematical Soc.).
Bloch, Immanuel, Jean Dalibard, and Sylvain Nascimbene
(2012), “Quantum simulations with ultracold quantum
gases,” Nature Physics 8 (4), 267–276.
Bloembergen, Nicolaas, Edward Mills Purcell, and Robert V
Pound (1948), “Relaxation effects in nuclear magnetic resonance absorption,” Physical review 73 (7), 679.
Bloembergen, Nicolaas, EM Purcell, and RV Pound (1947),
“Nuclear magnetic relaxation,” Nature 160 (4066), 475–
476.
Bluvstein, Dolev, Ahmed Omran, Harry Levine, Alexander Keesling, Giulia Semeghini, Sepehr Ebadi, Tout T
Wang, Alexios A Michailidis, Nishad Maskara, Wen Wei
Ho, et al. (2021), “Controlling quantum many-body dynamics in driven rydberg atom arrays,” Science 371 (6536),
1355–1359.
Bohr, Tomas, Per Bak, and Mogens Hφgh Jensen (1984),
“Transition to chaos by interaction of resonances in dissipative systems. ii. josephson junctions, charge-density waves,
and standard maps,” Physical review A 30 (4), 1970.
Booker, Cameron, Berislav Buˇca, and Dieter Jaksch (2020),
“Non-stationarity and dissipative time crystals: spectral
properties and finite-size effects,” New Journal of Physics
22 (8), 085007.
Bordia, Pranjal, Henrik L¨uschen, Ulrich Schneider, Michael
Knap, and Immanuel Bloch (2017), “Periodically driving
a many-body localized quantum system,” Nature Physics
13 (5), 460–464.
Brown, Stuart E, George Mozurkewich, and George Gr¨uner
(1984), “Subharmonic shapiro steps and devil’s-staircase
behavior in driven charge-density-wave systems,” Physical
review letters 52 (25), 2277.
Bruno, Patrick (2013), “Impossibility of spontaneously rotating time crystals: a no-go theorem,” Physical review letters
111 (7), 070402.
Buˇca, Berislav, and Dieter Jaksch (2019), “Dissipation induced nonstationarity in a quantum gas,” Physical review
letters 123 (26), 260401.
Buˇca, Berislav, Joseph Tindall, and Dieter Jaksch (2019),
“Non-stationary coherent quantum many-body dynamics
through dissipation,” Nature Communications 10 (1), 1–6.
Buchleitner, Andreas, and Dominique Delande (1995),
“Nondispersive electronic wave packets in multiphoton processes,” Physical review letters 75 (8), 1487.
Buchleitner, Andreas, Dominique Delande, and Jakub Zakrzewski (2002), “Non-dispersive wave packets in periodically driven quantum systems,” Physics reports 368 (5),
409–547.
Bukov, Marin, Luca D’Alessio, and Anatoli Polkovnikov
(2015), “Universal high-frequency behavior of periodically
driven systems: from dynamical stabilization to floquet engineering,” Advances in Physics 64 (2), 139–226.
Bunimovich, Leonid A, and Ya G Sinai (1988), “Spacetime
31
chaos in coupled map lattices,” Nonlinearity 1 (4), 491.
Chi, Huan-Hang, and Hong-Jian He (2014), “Single-valued
hamiltonian via legendre–fenchel transformation and time
translation symmetry,” Nuclear Physics B 885, 448–458.
Chinzei, Koki, and Tatsuhiko N Ikeda (2020), “Time crystals protected by floquet dynamical symmetry in hubbard
models,” Physical Review Letters 125 (6), 060601.
Chirikov, Boris V (1979), “A universal instability of manydimensional oscillator systems,” Physics reports 52 (5),
263–379.
Choi, Jae-yoon, Sebastian Hild, Johannes Zeiher, Peter
Schauß, Antonio Rubio-Abadal, Tarik Yefsah, Vedika Khemani, David A Huse, Immanuel Bloch, and Christian Gross
(2016), “Exploring the many-body localization transition in
two dimensions,” Science 352 (6293), 1547–1552.
Choi, Joonhee, Hengyun Zhou, Helena S Knowles, Renate
Landig, Soonwon Choi, and Mikhail D Lukin (2020), “Robust dynamic hamiltonian engineering of many-body spin
systems,” Physical Review X 10 (3), 031002.
Choi, Soonwon, Joonhee Choi, Renate Landig, Georg Kucsko,
Hengyun Zhou, Junichi Isoya, Fedor Jelezko, Shinobu Onoda, Hitoshi Sumiya, Vedika Khemani, et al. (2017a), “Observation of discrete time-crystalline order in a disordered
dipolar many-body system,” Nature 543 (7644), 221–225.
Choi, Soonwon, Norman Y Yao, and Mikhail D Lukin
(2017b), “Quantum metrology based on strongly correlated
matter,” arXiv preprint arXiv:1801.00042.
Choudhury, A Ghose, and Partha Guha (2019), “Branched
hamiltonians and time translation symmetry breaking in
equations of the li´enard type,” Modern Physics Letters A
34 (32), 1950263.
Cornfeld, Isaac P, Sergej V Fomin, and Yakov Grigorevich
Sinai (2012), Ergodic theory, Vol. 245 (Springer Science &
Business Media).
Crowley, Philip JD, Ivar Martin, and Anushya Chandran (2019), “Topological classification of quasiperiodically driven quantum systems,” Physical Review B 99 (6),
064306.
Dai, Jin, Antti J Niemi, and Xubiao Peng (2020), “Classical
hamiltonian time crystals–general theory and simple examples,” New Journal of Physics 22 (8), 085006.
Dai, Jin, Antti J Niemi, Xubiao Peng, and Frank Wilczek
(2019), “Truncated dynamics, ring molecules, and mechanical time crystals,” Physical Review A 99 (2), 023425.
D’Alessio, Luca, and Marcos Rigol (2014), “Long-time Behavior of Isolated Periodically Driven Interacting Lattice
Systems,” Physical Review X 4 (4), 041048.
De Roeck, Wojciech, and Fran¸cois Huveneers (2017), “Stability and instability towards delocalization in many-body
localization systems,” Physical Review B 95 (15), 155129.
De Roeck, Wojciech, Francois Huveneers, Markus M¨uller, and
Mauro Schiulaz (2016), “Absence of many-body mobility
edges,” Physical Review B 93 (1), 014203.
Deutsch, J M (1991), “Quantum statistical mechanics in a
closed system,” Phys. Rev. A 43 (4), 2046–2049.
Ding, Mingzhou, Celso Grebogi, and Edward Ott (1989),
“Evolution of attractors in quasiperiodically forced systems: From quasiperiodic to strange nonchaotic to
chaotic,” Physical review A 39 (5), 2593.
Dobruvsin, Roland L, RL Dobrushin, VI Kriukov, and
AL Toom (1990), Stochastic cellular systems: ergodicity,
memory, morphogenesis (Manchester University Press).
Doggen, Elmer VH, Igor V Gornyi, and Dmitry G Polyakov
(2021), “Stark many-body localization: Evidence for
hilbert-space shattering,” Physical Review B 103 (10),
L100202.
Dogra, Nishant, Manuele Landini, Katrin Kroeger, Lorenz
Hruby, Tobias Donner, and Tilman Esslinger (2019),
“Dissipation-induced structural instability and chiral dynamics in a quantum gas,” Science 366 (6472), 1496–1499.
Dumitrescu, Philipp T, Romain Vasseur, and Andrew C Potter (2018), “Logarithmically slow relaxation in quasiperiodically driven random spin chains,” Physical review letters
120 (7), 070602.
D’Alessio, Luca, and Anatoli Polkovnikov (2013), “Manybody energy localization transition in periodically driven
systems,” Annals of Physics 333, 19–33.
Eckardt, Andr´e, and Egidijus Anisimovas (2015), “Highfrequency approximation for periodically driven quantum
systems from a floquet-space perspective,” New journal of
physics 17 (9), 093039.
Edwards, W Stuart, and S Fauve (1994), “Patterns and quasipatterns in the faraday experiment,” Journal of Fluid Mechanics 278, 123–148.
Edwards, W Stuart, and St´ephane Fauve (1993), “Parametrically excited quasicrystalline surface waves,” Physical Review E 47 (2), R788.
Else, Dominic V, Bela Bauer, and Chetan Nayak (2016), “Floquet time crystals,” Physical review letters 117 (9), 090402.
Else, Dominic V, Bela Bauer, and Chetan Nayak (2017),
“Prethermal phases of matter protected by timetranslation symmetry,” Physical Review X 7 (1), 011026.
Else, Dominic V, Wen Wei Ho, and Philipp T Dumitrescu
(2020a), “Long-lived interacting phases of matter protected
by multiple time-translation symmetries in quasiperiodically driven systems,” Physical Review X 10 (2), 021032.
Else, Dominic V, Christopher Monroe, Chetan Nayak, and
Norman Y Yao (2020b), “Discrete time crystals,” Annual
Review of Condensed Matter Physics 11, 467–499.
Fan, Chu-hui, D Rossini, Han-Xiao Zhang, Jin-Hui Wu, M Artoni, and GC La Rocca (2020), “Discrete time crystal in a
finite chain of rydberg atoms without disorder,” Physical
Review A 101 (1), 013417.
Faraday, Michael (1831), “Xvii. on a peculiar class of acoustical figures; and on certain forms assumed by groups of particles upon vibrating elastic surfaces,” Philosophical transactions of the Royal Society of London (121), 299–340.
Feller, William (1957), “An introduction to probability theory
and its applications,” .
Fisher, Michael E, Shang-keng Ma, and BG Nickel (1972),
“Critical exponents for long-range interactions,” Physical
Review Letters 29 (14), 917.
Flatt´e, Michael E, and Martin Holthaus (1996), “Classical
and quantum dynamics of a periodically driven particle in
a triangular well,” annals of physics 245 (1), 113–146.
Flicker, Felix (2018), “Time quasilattices in dissipative dynamical systems,” SciPost Physics 5 (1).
Floquet, G (1883), “Sur les ´equations diff´erentielles lin´eaires
`a coefficients p´eriodiques,” Annales scientifiques de l’Ecole ´
Normale Sup´erieure 2e s´erie, 12, 47–88.
Fr´erot, Ir´en´ee, and Tommaso Roscilde (2018), “Quantum critical metrology,” Phys. Rev. Lett. 121, 020402.
Frey, Philipp, and Stephan Rachel (2022), “Realization
of a discrete time crystal on 57 qubits of a quantum computer,” Science Advances 8 (9), eabm7652,
https://www.science.org/doi/pdf/10.1126/sciadv.abm7652.
Fulton, William, and Joe Harris (2013), Representation the-
32
ory: a first course, Vol. 129 (Springer Science & Business
Media).
G´acs, Peter (2001), “Reliable cellular automata with selforganization,” Journal of Statistical Physics 103 (1), 45–
267.
Gacs, Peter (2021), “A new version of toom’s proof,” arXiv
preprint arXiv:2105.05968.
G´acs, Peter, and John Reif (1988), “A simple threedimensional real-time reliable cellular array,” Journal of
Computer and System Sciences 36 (2), 125–147.
Gambetta, FM, F Carollo, Achilleas Lazarides, I Lesanovsky,
and JP Garrahan (2019a), “Classical stochastic discrete
time crystals,” Physical Review E 100 (6), 060105.
Gambetta, FM, F Carollo, M Marcuzzi, JP Garrahan, and
I Lesanovsky (2019b), “Discrete time crystals in the absence of manifest symmetries or disorder in open quantum
systems,” Physical review letters 122 (1), 015701.
Gielis, G, and RS MacKay (2000), “Coupled map lattices with
phase transition,” Nonlinearity 13 (3), 867.
Giergiel, Krzysztof, Arkadiusz Kuro´s, and Krzysztof Sacha
(2019), “Discrete time quasicrystals,” Physical Review B
99 (22), 220303.
Giergiel, Krzysztof, Artur Miroszewski, and Krzysztof Sacha
(2018), “Time crystal platform: from quasicrystal structures in time to systems with exotic interactions,” Physical
Review Letters 120 (14), 140401.
Giergiel, Krzysztof, Tien Tran, Ali Zaheer, Arpana Singh, Andrei Sidorov, Krzysztof Sacha, and Peter Hannaford (2020),
“Creating big time crystals with ultracold atoms,” New
Journal of Physics 22 (8), 085004.
Givental, Alexander B, Boris A. Khesin, Jerrold E. Marsden, Alexander N. Varchenko, Victor A. Vassiliev, Oleg Ya.
Viro, and Vladimir M. Zakalyukin, Eds. (2009), “Proof of
a theorem of a. n. kolmogorov on the invariance of quasiperiodic motions under small perturbations of the hamiltonian,” in Collected Works: Representations of Functions, Celestial Mechanics and KAM Theory, 1957–1965
(Springer Berlin Heidelberg, Berlin, Heidelberg) pp. 267–
294.
Goldman, Nathan, G Juzeli¯unas, Patrik Ohberg, and Ian B ¨
Spielman (2014), “Light-induced gauge fields for ultracold
atoms,” Reports on Progress in Physics 77 (12), 126401.
Gommers, R, S Denisov, and F Renzoni (2006), “Quasiperiodically driven ratchets for cold atoms,” Physical review
letters 96 (24), 240604.
Gong, Zongping, Ryusuke Hamazaki, and Masahito Ueda
(2018), “Discrete time-crystalline order in cavity and circuit qed systems,” Physical review letters 120 (4), 040404.
Gray, Lawrence F (2001), “A reader’s guide to gacs’s “positive
rates” paper,” Journal of Statistical Physics 103 (1), 1–44.
Gring, Michael, Maximilian Kuhnert, Tim Langen, Takuya
Kitagawa, Bernhard Rauer, Matthias Schreitl, Igor Mazets,
D Adu Smith, Eugene Demler, and J¨org Schmiedmayer
(2012), “Relaxation and prethermalization in an isolated
quantum system,” Science 337 (6100), 1318–1322.
Grinstein, G, C Jayaprakash, and Yu He (1985), “Statistical mechanics of probabilistic cellular automata,” Physical
review letters 55 (23), 2527.
Gr¨uner, G, A Zawadowski, and PM Chaikin (1981), “Nonlinear conductivity and noise due to charge-density-wave
depinning in nb se 3,” Physical Review Letters 46 (7), 511.
Gr¨uner, George (1988), “The dynamics of charge-density
waves,” Reviews of modern physics 60 (4), 1129.
Guo, Lingzhen, and Pengfei Liang (2020), “Condensed matter
physics in time crystals,” New Journal of Physics 22 (7),
075003.
Guo, Qiujiang, Chen Cheng, Hekang Li, Shibo Xu, Pengfei
Zhang, Zhen Wang, Chao Song, Wuxin Liu, Wenhui Ren,
Hang Dong, et al. (2020), “Stark many-body localization
on a superconducting quantum processor,” arXiv preprint
arXiv:2011.13895.
Gutowitz, Howard (1991), Cellular automata: Theory and experiment (MIT press).
Hannaford, Peter andSacha, Krzysztof (2022), “Condensed
matter physics in big discrete time crystals,” arXiv preprint
arXiv:2202.05544.
Hayashi, Chihiro (1953), “Subharmonic oscillations in nonlinear systems,” Journal of Applied Physics 24 (5), 521–529.
Held, GA, and Carson Jeffries (1986), “Quasiperiodic transitions to chaos of instabilities in an electron-hole plasma
excited by ac perturbations at one and at two frequencies,”
Physical review letters 56 (11), 1183.
Ho, Wen Wei, Soonwon Choi, Mikhail D Lukin, and Dmitry A
Abanin (2017), “Critical time crystals in dipolar systems,”
Physical review letters 119 (1), 010602.
Ho, Wen Wei, Soonwon Choi, Hannes Pichler, and Mikhail D
Lukin (2019), “Periodic orbits, entanglement, and quantum
many-body scars in constrained models: Matrix product
state approach,” Physical review letters 122 (4), 040603.
Hodson, Wade, and Christopher Jarzynski (2021), “Energy
diffusion and absorption in chaotic systems with rapid periodic driving,” Physical Review Research 3 (1), 013219.
Holthaus, Martin (1995), “On the classical-quantum correspondence for periodically time dependent systems,”
Chaos, Solitons & Fractals 5 (7), 1143–1167.
Holthaus, Martin, and Michael E Flatt´e (1994), “Subharmonic generation in quantum systems,” Physics Letters A
187 (2), 151–156.
Howell, Owen, Phillip Weinberg, Dries Sels, Anatoli
Polkovnikov, and Marin Bukov (2019), “Asymptotic
prethermalization in periodically driven classical spin
chains,” Phys. Rev. Lett. 122 (1), 010602.
Huang, Yi, Tongcang Li, and Zhang-qi Yin (2018),
“Symmetry-breaking dynamics of the finite-size lipkinmeshkov-glick model near ground state,” Physical Review
A 97 (1), 012115.
Iemini, F, A Russomanno, J Keeling, M Schir`o, M Dalmonte,
and R Fazio (2018), “Boundary time crystals,” Physical
review letters 121 (3), 035301.
Imbrie, John Z (2016), “On many-body localization for quantum spin chains,” Journal of Statistical Physics 163 (5),
998–1048.
Inoue, J-I, and A. Tanaka (2010), “Photoinduced Transition
between Conventional and Topological Insulators in TwoDimensional Electronic Systems,” Physical Review Letters
105 (1), 017401, arXiv:1006.5283 [cond-mat.mtrl-sci].
Ippoliti, Matteo, Kostyantyn Kechedzhi, Roderich Moessner, SL Sondhi, and Vedika Khemani (2020), “Many-body
physics in the nisq era: quantum programming a discrete
time crystal,” arXiv preprint arXiv:2007.11602.
Jackson, Russell K, and Michael I Weinstein (2004), “Geometric analysis of bifurcation and symmetry breaking in a
gross—pitaevskii equation,” Journal of Statistical Physics
116 (1), 881–905.
Jiang, L, T. Kitagawa, J. Alicea, A. R. Akhmerov, D. Pekker,
G. Refael, J. I. Cirac, E. Demler, M. D. Lukin, and
P. Zoller (2011), “Majorana Fermions in Equilibrium and in
Driven Cold-Atom Quantum Wires,” Physical Review Let-
33
ters 106 (22), 220402, arXiv:1102.5367 [cond-mat.quantgas].
Kagan, Yu, and MI Klinger (1974), “Theory of quantum diffusion of atoms in crystals,” Journal of Physics C: Solid
State Physics 7 (16), 2791.
Kaneko, Kunihiko (1984), “Period-doubling of kink-antikink
patterns, quasiperiodicity in antiferro-like structures and
spatial intermittency in coupled logistic lattice: Towards a
prelude of a “field theory of chaos”,” Progress of Theoretical Physics 72 (3), 480–486.
Kaneko, Kunihiko (1992), “Overview of coupled map lattices,” Chaos: An Interdisciplinary Journal of Nonlinear
Science 2 (3), 279–282.
Kaneko, Kunihiko, and Tetsuro Konishi (1987), “Transition,
ergodicity and lyapunov spectra of hamiltonian dynamical
systems,” Journal of the Physical Society of Japan 56 (9),
2993–2996.
Kapral, Raymond (1985), “Pattern formation in twodimensional arrays of coupled, discrete-time oscillators,”
Physical Review A 31 (6), 3868.
Katok, Anatole, and Boris Hasselblatt (1997), Introduction
to the modern theory of dynamical systems, 54 (Cambridge
university press).
Keßler, Hans, Jayson G Cosme, Christoph Georges, Ludwig
Mathey, and Andreas Hemmerich (2020), “From a continuous to a discrete time crystal in a dissipative atom-cavity
system,” New Journal of Physics 22 (8), 085002.
Keßler, Hans, Jayson G Cosme, Michal Hemmerling, Ludwig Mathey, and Andreas Hemmerich (2019), “Emergent
limit cycles and time crystal dynamics in an atom-cavity
system,” Physical Review A 99 (5), 053605.
Keßler, Hans, Phatthamon Kongkhambut, Christoph
Georges, Ludwig Mathey, Jayson G. Cosme, and Andreas
Hemmerich (2021), “Observation of a dissipative time crystal,” Phys. Rev. Lett. 127, 043602.
von Keyserlingk, Curt W, Vedika Khemani, and Shivaji L
Sondhi (2016), “Absolute stability and spatiotemporal
long-range order in floquet systems,” Physical Review B
94 (8), 085112.
von Keyserlingk, Curt W, and Shivaji L Sondhi (2016a),
“Phase structure of one-dimensional interacting floquet systems. i. abelian symmetry-protected topological
phases,” Physical Review B 93 (24), 245145.
von Keyserlingk, Curt W, and Shivaji L Sondhi (2016b),
“Phase structure of one-dimensional interacting floquet
systems. ii. symmetry-broken phases,” Physical Review B
93 (24), 245146.
Khemani, Vedika, Michael Hermele, and Rahul Nandkishore (2020), “Localization from hilbert space shattering:
From theory to physical realizations,” Physical Review B
101 (17), 174204.
Khemani, Vedika, Achilleas Lazarides, Roderich Moessner, and Shivaji L Sondhi (2016), “Phase structure of
driven quantum systems,” Physical review letters 116 (25),
250401.
Khemani, Vedika, Roderich Moessner, and SL Sondhi
(2019), “A brief history of time crystals,” arXiv preprint
arXiv:1910.10745.
Khemani, Vedika, Roderich Moessner, and SL Sondhi (2021),
“A comment on” discrete time crystals: rigidity, criticality,
and realizations”,” arXiv preprint arXiv:2109.00551.
Khodjasteh, Kaveh, and Daniel A Lidar (2005), “Faulttolerant quantum dynamical decoupling,” Physical review
letters 95 (18), 180501.
Kjaergaard, Morten, Mollie E Schwartz, Jochen Braum¨uller,
Philip Krantz, Joel I-J Wang, Simon Gustavsson, and
William D Oliver (2020), “Superconducting qubits: Current state of play,” Annual Review of Condensed Matter
Physics 11, 369–395.
Kolmogorov, Andrey Nikolaevich (1954), “On conservation of
conditionally periodic motions for a small change in hamilton’s function,” in Dokl. Akad. Nauk SSSR, Vol. 98, pp.
527–530.
Kongkhambut, Phatthamon, Jim Skulte, Ludwig Mathey,
Jayson G Cosme, Andreas Hemmerich, and Hans Keßler
(2022), “Observation of a continuous time crystal,” Science
, eabo3382.
Kontorova, T, and Jl Frenkel (1938), “On the theory of plastic
deformation and twinning. ii.” Zh. Eksp. Teor. Fiz. 8, 1340–
1348.
Kosterlitz, JM (1976), “Phase transitions in long-range ferromagnetic chains,” Physical Review Letters 37 (23), 1577.
Kozin, Valerii K, and Oleksandr Kyriienko (2019), “Quantum
time crystals from hamiltonians with long-range interactions,” Physical review letters 123 (21), 210602.
Kshetrimayum, A, J Eisert, and DM Kennes (2020), “Stark
time crystals: Symmetry breaking in space and time,”
Physical Review B 102 (19), 195116.
Kucsko, Georg, Soonwon Choi, Joonhee Choi, Peter C Maurer, Hengyun Zhou, Renate Landig, Hitoshi Sumiya, Shinobu Onoda, Junichi Isoya, Fedor Jelezko, et al. (2018),
“Critical thermalization of a disordered dipolar spin system in diamond,” Physical review letters 121 (2), 023601.
Kumar, Krishna, and Laurette S Tuckerman (1994), “Parametric instability of the interface between two fluids,” Journal of Fluid Mechanics 279, 49–68.
Kuro´s, Arkadiusz, Rick Mukherjee, Weronika Golletz, Frederic Sauvage, Krzysztof Giergiel, Florian Mintert, and
Krzysztof Sacha (2020), “Phase diagram and optimal control for n-tupling discrete time crystal,” New Journal of
Physics 22 (9), 095001.
Kuwahara, Tomotaka, Takashi Mori, and Keiji Saito (2016),
“Floquet–magnus theory and generic transient dynamics in
periodically driven many-body quantum systems,” Annals
of Physics 367, 96–124.
Kyprianidis, Antonis, Francisco Machado, William Morong,
Patrick Becker, Kate S Collins, Dominic V Else, Lei Feng,
Paul W Hess, Chetan Nayak, Guido Pagano, et al. (2021),
“Observation of a prethermal discrete time crystal,” Science 372 (6547), 1192–1196.
Lasota, A, T-Y Li, and JA Yorke (1984), “Asymptotic periodicity of the iterates of markov operators,” Transactions
of the American Mathematical Society 286 (2), 751–764.
Lasota, Andrzej, and Michael C Mackey (2013), Chaos, fractals, and noise: stochastic aspects of dynamics, Vol. 97
(Springer Science & Business Media).
Lazarides, Achilleas, Arnab Das, and Roderich Moessner
(2015), “Fate of many-body localization under periodic
driving,” Physical review letters 115 (3), 030402.
Lazarides, Achilleas, Sthitadhi Roy, Francesco Piazza, and
Roderich Moessner (2020), “Time crystallinity in dissipative floquet systems,” Physical Review Research 2 (2),
022002.
Lebowitz, Joel L, Christian Maes, and Eugene R Speer (1990),
“Statistical mechanics of probabilistic cellular automata,”
Journal of statistical physics 59 (1), 117–170.
Lee, Hyun C, RS Newrock, DB Mast, SE Hebboul, JC Garland, and CJ Lobb (1991), “Subharmonic shapiro steps in
34
josephson-junction arrays,” Physical Review B 44 (2), 921.
Liao, Lei, Jasper Smits, Peter van der Straten, and HTC Stoof
(2019), “Dynamics of a space-time crystal in an atomic
bose-einstein condensate,” Physical Review A 99 (1),
013625.
Liggett, Thomas Milton (2012), Interacting particle systems,
Vol. 276.
Lin, Cheng-Ju, Anushya Chandran, and Olexei I Motrunich
(2020), “Slow thermalization of exact quantum many-body
scar states under perturbations,” Physical Review Research
2 (3), 033044.
Lindner, Netanel H, Gil Refael, and Victor Galitski (2011),
“Floquet topological insulator in semiconductor quantum
wells,” Nat. Phys. 7, 490–495.
Lled´o, Crist´obal, Th K Mavrogordatos, and MH Szyma´nska
(2019), “Driven bose-hubbard dimer under nonlocal dissipation: A bistable time crystal,” Physical Review B
100 (5), 054303.
Lled´o, Crist´obal, and Marzena H Szyma´nska (2020), “A dissipative time crystal with or without z2 symmetry breaking,”
New Journal of Physics 22 (7), 075002.
Losson, J´erˆome, and Michael C Mackey (1996), “Thermodynamic properties of coupled map lattices,” Stochastic and
spatial structures of dynamical systems , 41–69.
Losson, J´erˆome, John Milton, and Michael C Mackey (1995),
“Phase transitions in networks of chaotic elements with
short and long range interactions,” Physica D: Nonlinear
Phenomena 81 (1-2), 177–203.
Luitz, David J, Fran¸cois Huveneers, and Wojciech De Roeck
(2017), “How a small quantum bath can thermalize long
localized chains,” Physical review letters 119 (15), 150602.
Luitz, David J, Roderich Moessner, SL Sondhi, and Vedika
Khemani (2020), “Prethermalization without temperature,” Physical Review X 10 (2), 021046.
Lyu, Changyuan, Sayan Choudhury, Chenwei Lv, Yangqian
Yan, and Qi Zhou (2020), “Eternal discrete time crystal
beating the heisenberg limit,” Physical Review Research
2 (3), 033070.
MacDonald, AH, and Michael Plischke (1983), “Study of the
driven damped pendulum: Application to josephson junctions and charge-density-wave systems,” Physical Review
B 27 (1), 201.
Machado, Francisco, Dominic V Else, Gregory D
Kahanamoku-Meyer, Chetan Nayak, and Norman Y
Yao (2020), “Long-range prethermal phases of nonequilibrium matter,” Physical Review X 10 (1), 011043.
Machado, Francisco, Gregory D Kahanamoku-Meyer, Dominic V Else, Chetan Nayak, and Norman Y Yao (2019),
“Exponentially slow heating in short and long-range interacting floquet systems,” Physical Review Research 1 (3),
033202.
Mali, Petar, Jasmina Teki´c, Zoran Ivi´c, and Milan Panti´c
(2012), “Effects of noise on interference phenomena in the
presence of subharmonic shapiro steps,” Physical Review
E 86 (4), 046209.
Maskara, N, A. A. Michailidis, W. W. Ho, D. Bluvstein,
S. Choi, M. D. Lukin, and M. Serbyn (2021), “Discrete
time-crystalline order enabled by quantum many-body
scars: Entanglement steering via periodic driving,” Phys.
Rev. Lett. 127, 090602.
Matus, Pawe l, and Krzysztof Sacha (2019), “Fractional time
crystals,” Physical Review A 99 (3), 033626.
McCumber, DE (1968), “Effect of ac impedance on dc
voltage-current characteristics of superconductor weak-link
junctions,” Journal of Applied Physics 39 (7), 3113–3118.
McGinley, Max, Sthitadhi Roy, and SA Parameswaran (2021),
“Absolutely stable spatiotemporal order in noisy quantum
systems,” arXiv preprint arXiv:2111.02499.
McLachlan, NW (1947), “Mathieu functions of fractional order,” Journal of Mathematics and Physics 26 (1-4), 29–41.
Mi, Xiao, Matteo Ippoliti, Chris Quintana, Amy Greene,
Zijun Chen, Jonathan Gross, Frank Arute, Kunal Arya,
Juan Atalaya, Ryan Babbush, et al. (2021), “Observation
of time-crystalline eigenstate order on a quantum processor,” arXiv preprint arXiv:2107.13571.
Michailidis, AA, CJ Turner, Z Papi´c, DA Abanin, and
Maksym Serbyn (2020), “Stabilizing two-dimensional
quantum scars by deformation and synchronization,” Physical Review Research 2 (2), 022065.
Middleton, A Alan, Ofer Biham, PB Littlewood, and P Sibani
(1992), “Complete mode locking in models of chargedensity waves,” Physical review letters 68 (10), 1586.
Monroe, C, W. C. Campbell, L.-M. Duan, Z.-X. Gong, A. V.
Gorshkov, P. W. Hess, R. Islam, K. Kim, N. M. Linke,
G. Pagano, P. Richerme, C. Senko, and N. Y. Yao (2021),
“Programmable quantum simulations of spin systems with
trapped ions,” Rev. Mod. Phys. 93, 025001.
Mori, Takashi (2018), “Floquet prethermalization in periodically driven classical spin systems,” Phys. Rev. B 98 (10),
104303.
Mori, Takashi, Tomotaka Kuwahara, and Keiji Saito (2016),
“Rigorous bound on energy absorption and generic relaxation in periodically driven quantum systems,” Physical
review letters 116 (12), 120401.
Morita, Hidetoshi, and Kunihiko Kaneko (2006), “Collective
oscillation in a hamiltonian system,” Physical review letters
96 (5), 050602.
Morong, William, Fangli Liu, Patrick Becker, KS Collins, Lei
Feng, Antonis Kyprianidis, Guido Pagano, Tianyu You,
AV Gorshkov, and Christopher Monroe (2021), “Observation of stark many-body localization without disorder,”
arXiv preprint arXiv:2102.07250.
M¨oser, J (1962), “On invariant curves of area-preserving mappings of an annulus,” Nachr. Akad. Wiss. G¨ottingen, II ,
1–20.
Moudgalya, Sanjay, David A Huse, and Vedika Khemani
(2020), “Perturbative instability towards delocalization at
phase transitions between mbl phases,” arXiv preprint
arXiv:2008.09113.
Nandkishore, Rahul, and David A Huse (2015), “Many-body
localization and thermalization in quantum statistical mechanics,” Annu. Rev. Condens. Matter Phys. 6 (1), 15–38.
van Nieuwenburg, Evert, Yuval Baum, and Gil Refael
(2019), “From bloch oscillations to many-body localization in clean interacting systems,” Proceedings of
the National Academy of Sciences 116 (19), 9269–9274,
https://www.pnas.org/content/116/19/9269.full.pdf.
Nozi`eres, Philippe (2013), “Time crystals: Can diamagnetic
currents drive a charge density wave into rotation?” EPL
(Europhysics Letters) 103 (5), 57008.
Olver, Peter J (1982), “A nonlinear hamiltonian structure for
the euler equations,” Journal of Mathematical Analysis and
Applications 89 (1), 233–250.
Pal, Soham, Naveen Nishad, TS Mahesh, and GJ Sreejith
(2018), “Temporal order in periodically driven spins in starshaped clusters,” Physical review letters 120 (18), 180602.
Palmer, RG (1982), “Broken ergodicity,” Advances in Physics
31 (6), 669–735.
35
Pedersen, PAULI (1980), “Stability of the solutions to
mathieu-hill equations with damping,” Ingenieur-Archiv
49 (1), 15–29.
Pedersen, PO (1935), “Subharmonics in forced oscillations in
dissipative systems. part i,” The Journal of the Acoustical
Society of America 6 (4), 227–238.
Peng, Pai, Chao Yin, Xiaoyang Huang, Chandrasekhar Ramanathan, and Paola Cappellaro (2021), “Floquet prethermalization in dipolar spin chains,” Nature Physics 17 (4),
444–447.
Petersen, Karl E (1989), Ergodic theory, Vol. 2 (Cambridge
University Press).
Pizzi, Andrea, Johannes Knolle, and Andreas Nunnenkamp
(2019), “Period-n discrete time crystals and quasicrystals
with ultracold bosons,” Physical review letters 123 (15),
150601.
Pizzi, Andrea, Johannes Knolle, and Andreas Nunnenkamp
(2021a), “Higher-order and fractional discrete time crystals
in clean long-range interacting systems,” Nature communications 12 (1), 1–7.
Pizzi, Andrea, Andreas Nunnenkamp, and Johannes Knolle
(2021b), “Bistability and time crystals in long-ranged directed percolation,” Nature communications 12 (1), 1–8.
Pizzi, Andrea, Andreas Nunnenkamp, and Johannes Knolle
(2021c), “(classical) prethermal phases of matter,” arXiv
preprint arXiv:2104.13928.
Ponte, Pedro, Zlatko Papi´c, Fran¸cois Huveneers, and
Dmitry A Abanin (2015), “Many-body localization in periodically driven systems,” Physical review letters 114 (14),
140401.
Potirniche, I-D, Andrew C Potter, Monika Schleier-Smith,
Ashvin Vishwanath, and Norman Y Yao (2017), “Floquet
symmetry-protected topological phases in cold-atom systems,” Physical review letters 119 (12), 123601.
Potter, Andrew C, Takahiro Morimoto, and Ashvin Vishwanath (2016), “Classification of interacting topological
floquet phases in one dimension,” Physical Review X 6 (4),
041001.
Prakash, Gyan, Arvind Raman, Jeffrey Rhoads, and
Ronald G Reifenberger (2012), “Parametric noise squeezing
and parametric resonance of microcantilevers in air and liquid environments,” Review of Scientific Instruments 83 (6),
065109.
Preskill, John (2018), “Quantum computing in the nisq era
and beyond,” Quantum 2, 79.
Prosen, T (1998), “Time Evolution of a Quantum Many-Body
System: Transition from Integrability to Ergodicity in the
Thermodynamic Limit,” Physical Review Letters 80, 1808–
1811, cond-mat/9707180.
Rahav, Saar, Ido Gilary, and Shmuel Fishman (2003), “Time
independent description of rapidly oscillating potentials,”
Physical review letters 91 (11), 110404.
Randall, J, CE Bradley, FV van der Gronden, A Galicia,
MH Abobeih, M Markham, DJ Twitchen, F Machado,
NY Yao, and TH Taminiau (2021), “Observation of a
many-body-localized discrete time crystal with a programmable spin-based quantum simulator,” arXiv preprint
arXiv:2107.00736.
Rayleigh, Lord (1883a), “Vii. on the crispations of fluid resting upon a vibrating support,” The London, Edinburgh,
and Dublin Philosophical Magazine and Journal of Science
16 (97), 50–58.
Rayleigh, Lord (1883b), “Xxxiii. on maintained vibrations,”
The London, Edinburgh, and Dublin Philosophical Magazine and Journal of Science 15 (94), 229–235.
Ringot, Jean, Pascal Szriftgiser, Jean-Claude Garreau, and
Dominique Delande (2000), “Experimental evidence of dynamical localization and delocalization in a quasiperiodic
driven system,” Physical review letters 85 (13), 2741.
Romeiras, Filipe J, and Edward Ott (1987), “Strange nonchaotic attractors of the damped pendulum with quasiperiodic forcing,” Physical Review A 35 (10), 4404.
Rovny, Jared, Robert L Blum, and Sean E Barrett (2018a),
“Observation of discrete-time-crystal signatures in an ordered dipolar many-body system,” Physical review letters
120 (18), 180603.
Rovny, Jared, Robert L Blum, and Sean E Barrett (2018b),
“P 31 nmr study of discrete time-crystalline signatures in
an ordered crystal of ammonium dihydrogen phosphate,”
Physical Review B 97 (18), 184301.
Roy, Rahul, and Fenner Harper (2016), “Abelian floquet
symmetry-protected topological phases in one dimension,”
Physical Review B 94 (12), 125105.
Roy, Rahul, and Fenner Harper (2017), “Periodic table for
floquet topological insulators,” Physical Review B 96 (15),
155118.
Rubio-Abadal, Antonio, Matteo Ippoliti, Simon Hollerith,
David Wei, Jun Rui, SL Sondhi, Vedika Khemani, Christian Gross, and Immanuel Bloch (2020), “Floquet prethermalization in a bose-hubbard system,” Physical Review X
10 (2), 021044.
Rugar, D, and P Gr¨utter (1991), “Mechanical parametric amplification and thermomechanical noise squeezing,” Physical Review Letters 67 (6), 699.
Russomanno, Angelo, Fernando Iemini, Marcello Dalmonte,
and Rosario Fazio (2017), “Floquet time crystal in the
lipkin-meshkov-glick model,” Physical Review B 95 (21),
214307.
Sacha, Krzysztof (2015), “Modeling spontaneous breaking of
time-translation symmetry,” Physical Review A 91 (3),
033617.
Sacha, Krzysztof (2020), Time crystals (Springer).
Sacha, Krzysztof, and Jakub Zakrzewski (2017), “Time crystals: a review,” Reports on Progress in Physics 81 (1),
016401.
Sahay, Rahul, Francisco Machado, Bingtian Ye, Chris R Laumann, and Norman Y Yao (2021), “Emergent ergodicity at
the transition between many-body localized phases,” Physical Review Letters 126 (10), 100604.
Sala, Pablo, Tibor Rakovszky, Ruben Verresen, Michael
Knap, and Frank Pollmann (2020), “Ergodicity breaking arising from hilbert space fragmentation in dipoleconserving hamiltonians,” Physical Review X 10 (1),
011047.
Scherg, Sebastian, Thomas Kohlert, Pablo Sala, Frank
Pollmann, Bharath Hebbe Madhusudhana, Immanuel
Bloch, and Monika Aidelsburger (2021), “Observing nonergodicity due to kinetic constraints in tilted fermi-hubbard
chains,” Nature Communications 12 (1), 1–8.
Schulz, Maximilian, CA Hooley, Roderich Moessner, and
F Pollmann (2019), “Stark many-body localization,” Physical review letters 122 (4), 040606.
Seibold, Kilian, Riccardo Rota, and Vincenzo Savona (2020),
“Dissipative time crystal in an asymmetric nonlinear photonic dimer,” Physical Review A 101 (3), 033839.
Sels, Dries, and Anatoli Polkovnikov (2021), “Dynamical obstruction to localization in a disordered spin chain,” Physical Review E 104 (5), 054105.
36
Serbyn, Maksym, Dmitry A Abanin, and Zlatko Papi´c (2021),
“Quantum many-body scars and weak breaking of ergodicity,” Nature Physics 17 (6), 675–685.
Sethna, James P, and Eric D Siggia (1984), “Universal transition in a dynamical system forced at two incommensurate
frequencies,” Physica D: Nonlinear Phenomena 11 (1-2),
193–211.
Shapere, Alfred, and Frank Wilczek (2012a), “Branched
quantization,” Physical review letters 109 (20), 200402.
Shapere, Alfred, and Frank Wilczek (2012b), “Classical time
crystals,” Physical review letters 109 (16), 160402.
Shapere, Alfred D, and Frank Wilczek (2019), “Regularizations of time-crystal dynamics,” Proceedings of the National Academy of Sciences 116 (38), 18772–18776.
Shapiro, Sidney (1963), “Josephson currents in superconducting tunneling: The effect of microwaves and other observations,” Physical Review Letters 11 (2), 80.
Shirley, Jon H (1965), “Solution of the schr¨odinger equation with a hamiltonian periodic in time,” Physical Review
138 (4B), B979.
Silber, Mary, Chad M Topaz, and Anne C Skeldon (2000),
“Two-frequency forced faraday waves: weakly damped
modes and pattern selection,” Physica D: nonlinear phenomena 143 (1-4), 205–225.
Sinai, Yaha G (1959), “On the notion of entropy of a dynamical system,” in Doklady of Russian Academy of Sciences,
Vol. 124, pp. 768–771.
Smith, Jacob, Aaron Lee, Philip Richerme, Brian Neyenhuis,
Paul W Hess, Philipp Hauke, Markus Heyl, David A Huse,
and Christopher Monroe (2016), “Many-body localization
in a quantum simulator with programmable random disorder,” Nature Physics 12 (10), 907–911.
Smits, J, HTC Stoof, and P van der Straten (2020), “On the
long-term stability of space-time crystals,” New Journal of
Physics 22 (10), 105001.
Smits, J, HTC Stoof, and P Van Der Straten (2021), “Spontaneous breaking of a discrete time-translation symmetry,”
Physical Review A 104 (2), 023318.
Smits, Jasper, Lei Liao, HTC Stoof, and Peter van der Straten
(2018), “Observation of a space-time crystal in a superfluid
quantum gas,” Physical review letters 121 (18), 185301.
Sørensen, Anders, and Klaus Mølmer (1999), “Quantum computation with ions in thermal motion,” Physical review letters 82 (9), 1971.
Srednicki, Mark (1994), “Chaos and quantum thermalization,” Phys. Rev. E 50 (2), 888–901, arXiv:condmat/9403051.
Strogatz, Steven H (2018), Nonlinear dynamics and chaos
with student solutions manual: With applications to
physics, biology, chemistry, and engineering (CRC press).
Suntajs, Jan, Janez Bonˇca, Tomaˇz Prosen, and Lev Vidmar ˇ
(2020), “Quantum chaos challenges many-body localization,” Physical Review E 102 (6), 062144.
Surace, Federica Maria, Angelo Russomanno, Marcello Dalmonte, Alessandro Silva, Rosario Fazio, and Fernando Iemini (2019), “Floquet time crystals in clock models,” Physical Review B 99 (10), 104303.
Taylor, James H, and Kumpati S Narendra (1969), “Stability
regions for the damped mathieu equation,” SIAM Journal
on Applied Mathematics 17 (2), 343–352.
Thakurathi, M, A. A. Patel, D. Sen, and A. Dutta
(2013), “Floquet generation of Majorana end modes and
topological invariants,” Phys. Rev. B 88 (15), 155133,
arXiv:1303.2300 [cond-mat.mes-hall].
Thiery, Thimoth´ee, Fran¸cois Huveneers, Markus M¨uller, and
Wojciech De Roeck (2018), “Many-body delocalization as
a quantum avalanche,” Physical review letters 121 (14),
140601.
Thorne, RE, WG Lyons, Joseph W Lyding, JR Tucker, and
John Bardeen (1987a), “Charge-density-wave transport in
quasi-one-dimensional conductors. i. current oscillations,”
Physical Review B 35 (12), 6348.
Thorne, RE, WG Lyons, JW Lyding, JR Tucker, and John
Bardeen (1987b), “Charge-density-wave transport in quasione-dimensional conductors. ii. ac-dc interference phenomena,” Physical Review B 35 (12), 6360.
Thouless, DJ (1969), “Long-range order in one-dimensional
ising systems,” Physical Review 187 (2), 732.
Toom, Andrei (1980), “Stable and attractive trajectories
in multicomponent systems,” in Multicomponent Random
Systems, Vol. 6 (Marcel Dekker) pp. 549–575.
Toom, Andrei (1995), “Cellular automata with errors: problems for students of probability,” Topics in contemporary
probability and its applications , 117–157.
Tr¨ager, Nick, Pawe l Gruszecki, Filip Lisiecki, Felix Groß, Johannes F¨orster, Markus Weigand, Hubert G lowi´nski, Piotr Ku´swik, Janusz Dubowik, Gisela Sch¨utz, et al. (2021),
“Real-space observation of magnon interaction with driven
space-time crystals,” Physical Review Letters 126 (5),
057201.
Tucker, Kristopher, Bihui Zhu, Robert J Lewis-Swan, Jamir
Marino, Felix Jimenez, Juan G Restrepo, and Ana Maria
Rey (2018), “Shattered time: can a dissipative time crystal
survive many-body correlations?” New Journal of Physics
20 (12), 123003.
Turner, Christopher J, Alexios A Michailidis, Dmitry A
Abanin, Maksym Serbyn, and Zlatko Papi´c (2018a), “Weak
ergodicity breaking from quantum many-body scars,” Nature Physics 14 (7), 745–749.
Turner, CJ, AA Michailidis, DA Abanin, Maksym Serbyn,
and Z Papic (2018b), “Quantum scarred eigenstates in a
rydberg atom chain: Entanglement, breakdown of thermalization, and stability to perturbations,” Physical Review B
98 (15), 155134.
Urbina, C, JF Jacquinot, and M Goldman (1982), “Rotating transverse helical nuclear magnetic ordering,” Physical
Review Letters 48 (3), 206.
Von Neumann, John (1952), “Probabilistic logics and the synthesis of reliable organisms from unreliable components,”
in Automata Studies.(AM-34), Volume 34 (Princeton University Press) pp. 43–98.
Von Plato, Jan (1991), “Boltzmann’s ergodic hypothesis,”
Archive for History of Exact Sciences 42 (1), 71–89.
Walters, Peter (2000), An introduction to ergodic theory,
Vol. 79 (Springer Science & Business Media).
Wang, Jia, Peter Hannaford, and Bryan J Dalton (2021a),
“Many-body effects and quantum fluctuations for discrete
time crystals in bose–einstein condensates,” New Journal
of Physics 23 (6), 063012.
Wang, Jia, Krzysztof Sacha, Peter Hannaford, and Bryan J
Dalton (2021b), “Discrete time crystals in bose-einstein
condensates and the symmetry-breaking edge in a simple
two-mode theory,” Physical Review A 104 (5), 053327.
Wang, Y H, H. Steinberg, P. Jarillo-Herrero, and N. Gedik
(2013), “Observation of Floquet-Bloch States on the Surface of a Topological Insulator,” Science 342, 453–457,
arXiv:1310.7563 [cond-mat.mes-hall].
Wannier, Gregory H (1959), Elements of solid state theory
37
(CUP Archive).
Watanabe, Haruki, and Masaki Oshikawa (2015), “Absence of
quantum time crystals,” Physical review letters 114 (25),
251603.
Waugh, JS, LM Huber, and U Haeberlen (1968), “Approach
to high-resolution nmr in solids,” Physical Review Letters
20 (5), 180.
Weidinger, Simon A, and Michael Knap (2017), “Floquet
prethermalization and regimes of heating in a periodically driven, interacting quantum system,” Scientific reports 7 (1), 1–10.
Wilczek, Frank (2012), “Quantum time crystals,” Physical
review letters 109 (16), 160401.
Xu, Huikai, Jingning Zhang, Jiaxiu Han, Zhiyuan Li,
Guangming Xue, Weiyang Liu, Yirong Jin, and Haifeng
Yu (2021), “Realizing discrete time crystal in an onedimensional superconducting qubit chain,” arXiv preprint
arXiv:2108.00942.
Yang, Xiaoqin, and Zi Cai (2021), “Dynamical transitions
and critical behavior between discrete time crystal phases,”
Physical Review Letters 126 (2), 020602.
Yang, Zhi-Cheng, Fangli Liu, Alexey V Gorshkov, and
Thomas Iadecola (2020), “Hilbert-space fragmentation
from strict confinement,” Physical review letters 124 (20),
207602.
Yao, Norman Y, Chris R Laumann, Sarang Gopalakrishnan,
Michael Knap, Markus Mueller, Eugene A Demler, and
Mikhail D Lukin (2014), “Many-body localization in dipolar systems,” Physical review letters 113 (24), 243002.
Yao, Norman Y, and Chetan Nayak (2018), “Time crystals in
periodically driven systems,” Physics Today 71 (9), 40–47,
https://doi.org/10.1063/PT.3.4020.
Yao, Norman Y, Chetan Nayak, Leon Balents, and Michael P
Zaletel (2020), “Classical discrete time crystals,” Nature
Physics 16 (4), 438–447.
Yao, Norman Y, Andrew C Potter, I-D Potirniche, and
Ashvin Vishwanath (2017), “Discrete time crystals: Rigidity, criticality, and realizations,” Physical review letters
118 (3), 030401.
Yao, Norman Y, Andrew C Potter, Ionut-Dragos Potirniche,
and Ashvin Vishwanath (2021), “Reply to comment on”
discrete time crystals: Rigidity criticality and realizations”,” arXiv preprint arXiv:2109.07485.
Ye, Bingtian, Francisco Machado, and Norman Y. Yao
(2021), “Classical prethermal discrete time crystals,”
arXiv:2104.13927 [quant-ph].
Zel’Dovich, Ya B (1973), “Scattering and emission of a quantum system in a strong electromagnetic wave,” Soviet
Physics Uspekhi 16 (3), 427.
Zettl, A, and G Gr¨uner (1983), “Observation of shapiro steps
in the charge-density-wave state of nbse3,” Solid state communications 46 (7), 501–504.
Zhang, Jiehang, PW Hess, A Kyprianidis, P Becker, A Lee,
J Smith, G Pagano, I-D Potirniche, Andrew C Potter,
A Vishwanath, et al. (2017), “Observation of a discrete
time crystal,” Nature 543 (7644), 217–220.
Zhang, Wenhua, and Kimberly L Turner (2004), “Noise analysis in parametric resonance based mass sensing,” in ASME
International Mechanical Engineering Congress and Exposition, Vol. 47144, pp. 363–367.
Zhao, Liu, Pengfei Yu, and Wei Xu (2013), “Hamiltonian description of singular lagrangian systems with spontaneously
broken time translation symmetry,” Modern Physics Letters A 28 (05), 1350002.
Zhou, Hengyun, Joonhee Choi, Soonwon Choi, Renate
Landig, Alexander M Douglas, Junichi Isoya, Fedor
Jelezko, Shinobu Onoda, Hitoshi Sumiya, Paola Cappellaro, et al. (2020), “Quantum metrology with strongly interacting spin systems,” Physical review X 10 (3), 031003.
Zhu, Bihui, Jamir Marino, Norman Y Yao, Mikhail D
Lukin, and Eugene A Demler (2019), “Dicke time crystals
in driven-dissipative quantum many-body systems,” New
Journal of Physics 21 (7), 073028.
Zhuang, Quntao, Francisco Machado, Norman Y Yao, and
Michael P Zaletel (2021), “An absolutely stable open time
crystal,” arXiv preprint arXiv:2110.00585.
Zlabys, Giedrius, Chu-hui Fan, Egidijus Anisimovas, and ˇ
Krzysztof Sacha (2021), “Six-dimensional time-space crystalline structures,” Physical Review B 103 (10), L100301.
Zounes, Randolph S, and Richard H. Rand (2002), “Subharmonic resonance in the non-linear mathieu equation,” International Journal of Non-Linear Mechanics 37 (1), 43–73.