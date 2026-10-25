Higher-order and fractional discrete time crystals in Floquet-driven Rydberg atoms
Bang Liu1,2
, Li-Hua Zhang1,2
, Qi-Feng Wang1,2
, Yu Ma1,2
, Tian-Yu Han1,2
, Jun Zhang1,2
, Zheng-Yuan
Zhang1,2
, Shi-Yao Shao1,2
, Qing Li1,2
, Han-Chao Chen1,2
, Bao-Sen Shi1,2
, and Dong-Sheng Ding1,2,†
1Key Laboratory of Quantum Information, University of Science and Technology of China; Hefei, Anhui 230026, China. and
2Synergetic Innovation Center of Quantum Information and Quantum Physics,
University of Science and Technology of China; Hefei, Anhui 230026, China.
Higher-order and fractional discrete time crystals (DTCs) are exotic phases of matter where the
discrete time translation symmetry is broken into
higher-order and non-integer category. Generation of these unique DTCs has been widely studied theoretically in different systems. However,
no current experimental methods can probe these
higher-order and fractional DTCs in any quantum many-body systems. We demonstrate an
experimental approach to observe higher-order
and fractional DTCs in Floquet-driven Rydberg
atomic gases. We have discovered multiple nDTCs with integer values of n = 2, 3, and 4, and
others ranging up to 14, along with fractional nDTCs with n values beyond the integers. The
system response can transition between adjacent
integer DTCs, during which the fractional DTCs
are investigated. Study of higher-order and fractional DTCs expands fundamental knowledge of
non-equilibrium dynamics and is promising for
discovery of more complex temporal symmetries
beyond the single discrete time translation symmetry.
INTRODUCTION
Discovery and exploration of the phenomenon of spontaneous breaking of the discrete time translation symmetry, which results in realization of a counterintuitive phase of matter that was initially proposed by
Wilczek [1], have sparked enormous interest in the condensed matter physics field. These elusive structures exhibit recurring patterns over time, thus providing a platform to study the distinctive temporal symmetry breaking in different systems both experimentally and theoretically [2–16]. The response of the system in time is crystallized exhibiting period doubling effect [2, 3], and not for
the time itself. In general, time crystals can be divided
into discrete and continuous time crystals [17–21] that
exhibit discrete and continuous time-translation symmetry breaking, respectively. In addition, stabilized dissipative time crystals [22] and prethermal discrete time
crystals (DTCs) [23, 24] in driven and dissipative systems
† dds@ustc.edu.cn
have been reported. However, the emergent symmetry is
not restricted to a single time translation symmetry [20],
and the different subharmonics are thus nontrivial and
correspond to higher-order integer DTCs and fractional
DTCs, which have been widely studied theoretically [25–
32]. Similar to the integer DTC, a fractional DTC is
an exotic phase of matter that exhibits time-translation
symmetry breaking in the form of fractionalization. In a
fractional time crystal, the system’s behavior is repeated
periodically, and not only in discrete time steps but also
with a fractional multiple of the driving period proposed
in the literature [30, 32, 33].
The large dipole moment of the Rydberg atom allows
researchers to build a quantum many-body system that
can be used to study many-body dynamics and quantum
scars [34–37], non-equilibrium phase transition, and selforganized criticality [38–43]. In addition, a DTC can be
realized based on the emergence of a metastable regime
in an open Rydberg atom system [44]. In the open Rydberg atom system, the response of the Rydberg atom
population is repeated periodically and breaks ergodicity without periodic driving, thus obeying a limit cycle
regime [45, 46] and resulting in a continuous time crystal [47]. These differ from a DTC phase by the use of
Floquet driving. Periodic Floquet driving and the longrange interactions between Rydberg atoms will break
the system’s equilibrium; the time translation symmetry
breaking will thus emerge as a complex process, providing a platform to observe the higher-order and fractional
DTCs.
In this work, we experimentally observe higher-order
and fractional DTCs in strongly interacting Rydberg
atoms under external radio-frequency (RF) field periodic driving conditions. The periodic pulses effectively
drive the system out of equilibrium, thus leading to complex subharmonic responses. The response periodicity is
an integral multiple of the driving period with n ≥ 2
[even beyond period doubling]. The higher-order DTCs
observed remain rigid with respect to subtle detuning
changes. We also observed the phase transition between
the second-order DTC (2-DTC) and the third-order DTC
(3-DTC). In addition, between adjacent integer higherorder DTCs, the probe transmission can oscillate within
a fractional driving period, which means that the system’s response is repeated periodically but is not limited
to integer driving periods. The experimental results show
good agreement with theoretical predictions. The findings for the higher-order and fractional DTCs realized
arXiv:2402.13657v4 [cond-mat.quant-gas] 19 Oct 2024
2
here could highlight the rich dynamics that can emerge
from driven and dissipative systems and open up new
avenues for exploration of non-equilibrium physics.
RESULTS
Physical model and experimental diagram
To observe breaking of the time translation symmetry, we constructed an experimental platform that combined a quantum many-body system with periodic Floquet driving. This many-body system includes N interacting two-level cesium atoms with a ground state |g⟩
and Rydberg states with sublevels |R1⟩ and |R2⟩ (with
decay rate γ). In the model, we apply square wave modulation to the detuning ∆(t) = ∆0 +∆ when 0 ≤ t < T /2,
and ∆(t) = ∆ when T /2 ≤ t < T. This can be realized
by applying the pulsed RF field in further experiments,
where ∆ represents the detuning of the laser beam and
∆0 is the RF field-induced energy shift; further details
are provided in Methods section. The lasers drive the
atoms along the z coordinate direction and the pulsed
RF field illuminates the atoms along the y direction, as
shown in Fig. 1(b).
The Hamiltonian of system is based on periodically
driving double Rydberg state model [47]:
Hˆ (t) = 1
2
X
i

Ω1σ
gR1
i + Ω2σ
gR2
i + h.c.
−
X
i

∆(t)n
R1
i + (∆(t) + δ)n
R2
i

+
X
i̸=j
Vij
n
R1
i n
R2
j +
1
2
(n
R1
i n
R1
j + n
R2
i n
R2
j
)

(1)
where σ
gr
i
(r = R1, R2) represents the i-th atom transition between the ground state |g⟩ and the Rydberg
state |r⟩, n
R1,R2
i
are the population operators for the
two Rydberg energy levels |R1⟩, and |R2⟩, and Vij are
the interactions between the Rydberg atoms located in
ri and rj [through the van der Waals interaction Vij =
C6/ |ri − rj |
6
]. The Lindblad jump terms are given by
Lr = (γr/2)P
i
(ˆσ
rg
i
ρˆσˆ
gr
i − {nˆ
r
i
, ρˆ}), which represents the
decay process from the Rydberg state |r⟩ (r = R1, R2)
to the ground state |g⟩. Because of the periodic feature
of ∆(t), the Hamiltonian of the system is symmetrical in
the discrete time translation, in which Hˆ (t) = Hˆ (t+nT)
(n ∈ Z). Using the mean-field treatment, we calculate
the master equation ∂tρˆ = i[H, ˆ ρˆ] + LR1
[ˆρ] + LR2
[ˆρ] and
obtain the matrix elements for ρR1R1
(t) and ρR2R2
(t),
see more details in Method Sections. This master equation, which includes the driven and dissipation system,
many-body interactions, and Floquet driving, provides a
way to determine the appearance of the non-equilibrium
dynamics and the emergence of time translation symmetry breaking.The subharmonic response of the Rydberg
atoms occurs because of the presence of the interaction
between Rydberg atoms and the external RF field periodic driving; this breaks the symmetry of time translation. Under specific conditions, the system will enter into
distinct stationary states that evolve periodically over a
long period of time, and it also exhibits Zn symmetry
(n ≥ 2) that is protected by Floquet driving [20].
Here, we show the simulated results for ρR2R2
(t) under the periodic modulation ∆(t) to simplify the explanation of the subharmonic responses, as shown in Fig.
1(c). Figure 1(c1) represents the population without interactions, where the population ρR2R2
(t) behaves with
a harmonic response to the driving signal. Figure 1(c2)
and (c3) show the results obtained when the interaction
strength V ̸= 0, where the population ρR2R2
(t) displays
subharmonic responses, showing the response frequencies
of f0/2 and f0/3 [where f0 is the driving frequency], respectively, as illustrated by the Fourier spectra in the
right column of Fig. 1(c). In this process, the periodic
driving signal and the interactions between the Rydberg
atoms produce the DTCs as a result of time translation
symmetry breaking. Additional simulated results for the
distinct higher-order and fractional DTCs can be found
in the Methods section.
In the experiments, we used an external pulsed RF field
to drive the cesium Rydberg atoms. The external RF
field with electric field component ERF and a frequency
of ω was modulated to produce a square wave. The RF
field perturbs the Rydberg states and induces additional
RF sidebands [48], thus shifting the Rydberg energy
levels. We applied a three-photon electromagneticallyinduced transparency (EIT) scheme to prepare the Rydberg atoms [from the ground state

6S1/2

to the Rydberg state

49P3/2

using three lasers with wavelengths
of 852 nm (probe), 1470 nm, and 780 nm], and measured
the Rydberg atom population based on the transmission
of the probe field [49, 50], see more details in Methods
section.
Higher-order DTCs
The observed subharmonic responses are unique features of DTCs that result from spontaneous breaking of
the discrete time-translation symmetry. We recorded the
time flows for probe transmission in the no-DTC, 2-DTC,
and 3-DTC regimes when varying the laser detuning ∆,
as shown in Fig. 2(a). In Fig. 2(a1), the system’s
response shows harmonics with the same frequency as
the driving RF field, and there are no peaks within the
0 < f < 2π×10 kHz section of the Fourier spectrum. In
this case, the system is located far away from the resonance, the interactions between the Rydberg atoms are
ignored, and thus the response is normal. However, when
we change the system to the 2-DTC regime, in which
the probe transmission oscillates with a periodicity of
2T with respect to the driving field [see the blue line in
Fig. 2(a2)], the period doubles. This period doubling
3
effect is consistent with theoretical predictions presented
in Ref. [44].
We also observed the phases of the higher-order nDTCs with n = 3 and 4, where these phases manifested
as periodic oscillations with triple and quadruple values
of T; the triple of T can be found as indicated by the
red line in Fig. 2(a3). The Fourier spectra of the oscillations in these scenarios demonstrate the appearance of
the fractional peaks for f0 with quantities of 1/2 and 1/3;
see the right column in Fig. 2(b4-b6). The responses obtained with n > 2 reveal that the system evolves within
the smaller discrete time-translation symmetry subgroup.
The higher-order DTCs are a consequence of the interactions between the driven-dissipative many-body system
and the periodic driving process.
These subharmonic oscillations arise due to manybody interactions, collective synchronization, and ergodicity breaking. The occurrence of these rigid and persistent subharmonic oscillations is a consequence of the
intricate interactions between the Rydberg atoms in the
system, leading to a breakdown of the dynamic equilibrium. The induced collective synchronization gives rise to
a phenomenon called “self-organization”, where the Rydberg atoms are collectively excited and display coherent
behavior on a macroscopic scale.
To map the full subharmonic responses of the system,
we vary the laser detuning ∆ and measure the Fourier
spectrum under periodic RF field driving with a repetition frequency of f0 = 2π × 10 kHz (with a period
of T), as depicted in Fig. 2(b). When we increased the
laser detuning ∆ from -2π×17.35 MHz to -2π×0.05 MHz,
the system response showed complex non-equilibrium dynamics. In Fig. 2(b), the system’s response shows oscillations with periods that are longer than that of the driving field. During this process, the system shows evolution with not only the doubled period 2T (Z2 symmetry),
but also with 3T and 4T, which exhibit Z3 and Z4 symmetries, respectively [30]. In addition, the higher-order
n-DTCs with n > 2 (indicated by the red dotted frame
shown in Fig. 2(b)) are robust against the perturbations,
as indicated by their stability when the detuning ∆ was
varied within a small range. When ∆ is increased further,
the 4-DTC no longer becomes rigid to small changes in
∆, and this results in a melting effect; see the Methods
section for further explanation of these results.
In the system, increasing the driving frequency f0 allowed us to observe the higher-n integer DTCs. We increased the frequency f0 to f0 = 2π×100 kHz and to
f0 = 2π×150 kHz, and measured the phase maps of
the Fourier spectrum, as shown in Fig. 3(a) and Fig.
3(c), respectively. Here, we selected a special detuning
range δ∆ in which higher-n DTCs exist. In Figs. 3(a)
and (c), we see comb-type structures in the Fourier spectrum when the f0-pulsed driving field is applied. These
comb lines correspond to the higher frequency orders of
n-DTCs with n = 8 and 9 in Fig. 3(a) and n = 14 in Fig.
3(c), and the Z8, Z9, and Z14 symmetries arise. Figure
3(b) and (d) show the Fourier spectra at ∆ = −2π×12.24
MHz and ∆ = −2π × 6.11 MHz, respectively. In these
two figures, we can see that the first peaks occur at frequencies of f0/9 and f0/14, respectively, thus revealing
their higher-order subharmonic responses to the driving
field. Here, the corresponding first-peak frequencies of
f0/9 [Fig.3(b)] and f0/14 [Fig.3(d)] are approximately
same. This corresponds to the inherent oscillated property which is determined by dynamics near the limit cycle regime. These experimentally observed higher-order
n-DTCs are consistent with the theoretical predictions
presented in Ref. [32].
Transition between distinct DTCs
The observed higher-order n-DTCs allow us to demonstrate the occurrence of phase transitions between adjacent integer DTCs. These phase transitions are the result
of breaking from the Z2 time translation symmetry to the
Z3 symmetry. The upper panel of Fig. 4(a) characterizes
the measured frequency difference ωd between splitted
peaks. The lower panel of Fig. 4(a) shows the phase diagram of the Fourier spectrum acquired by scanning the
laser detuning ∆ with high resolution. In the lower panel
of Fig. 4(a), we see that there are three regimes [marked
A, B, and C], including the 2-DTC regime, the 3-DTC
regime, and their transition. We plotted the Fourier spectra for these regimes, as shown in Fig. 4(b)-(e). Figure
4(b) shows a Fourier spectrum at ∆ = −2π×12.8 MHz,
in which there is a single peak that corresponds to the 2-
DTC. In Fig. 4(e), the two peaks in the Fourier spectrum
show the phase appearance of the 3-DTC.
The broken symmetry is characterized using a nonzero
order parameter that is defined as the width between
the two peaks ωd = f1 − f2, where f1 and f2 are the
frequencies corresponding to the two peaks. For the case
where ∆ < −2π × 12.44 MHz in regime A, the width
ωd is zero because the symmetry is not broken, and the
system response remains stable in the 2-DTC phase. For
the case where ∆ ≥ −2π × 12.44 MHz, the symmetry
of the 2-DTC is broken, and the width ωd then becomes
nonzero as the two peaks appear at around f = 2π×5
kHz with a ∆-dependent width; see area B in the lower
panel in Fig. 4(a). During the phase transition process,
the system response goes through a series of fractional
responses with 2 < n < 3. Therefore, we can map the
entire process of breaking from the Z2 time translation
symmetry to the Z3 symmetry. In Fig. 4(c) and (d),
we plotted two Fourier spectra at ∆ = −2π × 12.4 MHz
and ∆ = −2π×12.2 MHz, respectively, as examples. The
measured widths ωd = 2π×2.1 kHz and ωd = 2π×2.6 kHz
can be found in Fig. 4(c)-(d). These two spectra show
that the system is broken into a state with some type
of non-integer time translation symmetry. These states
are not robust to perturbations and therefore are not
rigorous fractional DTCs [32]. When the system is tuned
into area C, the system response then shows stability in
the 3-DTC phase.
4
We also characterized the phase transition from regime
A to regime B using the order parameter
ωd = [(∆ − ∆c)/a]
λ
(2)
Here, ∆c = −2π × 12.44 MHz represents the critical
point, λ = 0.5 is the fitted critical exponent, a is a coefficient. While in regime A [∆ < ∆c = −2π × 12.44 MHz],
ωd = 0. The onset of the phase transition is characterized by symmetry breaking accompanied by a nonzero
order parameter in regime B [as indicated by the red line
in the upper panel of Fig. 4(a)]. The continuity at ∆ indicates that the system undergoes a second-order continuous phase transition. Furthermore, the system transits
from the 2-DTC phase to the 4-DTC phase, where this
transition is accompanied by the symmetry being broken
two times within the detuning range from −2π × 14.0
MHz< ∆ < −2π × 10.7 MHz, as shown in Fig. 2(a).
Fractional DTCs
In this experiment, we also observed fractional nDTCs, as predicted in Ref. [32]. These observations of
the distinct higher-order n-DTCs allow us not only to
investigate the phase transition, but also to study the
characteristics of the intermediate states. We selected
the values of f0 = 2π×40 kHz, f0 = 2π×50 kHz, and f0
= 2π×60 kHz to study the transition between the distinct integer higher-order n-DTCs. Figure 5(a), (b), and
(c) show the phase maps of the corresponding Fourier
spectra, which were measured by scanning the laser detuning ∆. From these results, we can see that frequency
peaks occur between the adjacent integer n-DTCs, and
these peaks remain stable over a certain detuning range
δ∆. For example, there is a peak between the 6-DTC
and the 5-DTC, as shown in Fig. 5(a), and similar results can be seen in Fig. 5(b) and (c). These exotic
peaks correspond to the fractional n-DTCs, with n =
p/q, where p and q are coprime integers. Figure 5(d)-(f)
show the corresponding Fourier spectra of the fractional
DTCs. In addition to the adjacent integer n-DTCs, fractional n-DTCs with n = 11/2, 125/29, and 100/29 were
observed; see the orange lines in Fig. 5(d)-(f).
Whether or not n is integer and fractional is determined by the proportion in which the dynamical equilibrium is broken in the driving cycle. The observed
fractional n-DTCs come from the process of symmetry
breaking from high symmetry into fractional symmetry.
In this process, the ergodicity of system is delayed [20]
and a time average is considered equivalent to an ensemble average but only confined to a limited phase space. In
this case, the system does not explore all possible states
in phase space, and the Rydberg atoms become trapped
in a cyclic excitation and decay in a fractional manner,
exhibiting peculiar cluster excitations in spatial space.
The observed fractional DTCs are robust with respect to
the subtle variations in ∆. This robustness is due to the
emergence of the protected fractional symmetry created
by a combination of many-body interactions and Floquet
driving. This makes the fractional DTCs resistant to
perturbations and ensures that they preserve their timekeeping behavior, and thus confirms the results of investigations of stable fractional DTCs presented in Ref. [32].
In the experiments, it was not easy to observe the fractional DTCs between 2-DTC and 3-DTC because we can
only see a smooth gradient in Fig. 4(a). Because the rigid
range of the fractional DTCs between 2-DTC and 3-DTC
is relatively small, it is difficult to see a stable fractional
DTC within the limited stability range of the system.
However, the fractional DTCs between the n-DTCs with
high integer values of n are more stable than those with
relatively lower values; as a result, we can observe a fractional DTC between n = 5 and n = 6 that is more stable
than that observed between n = 3 and n = 4 [see Fig.
5(a) and Fig. 5(c)]. As our system is near the limit cycle
regime, there is an inherent oscillated frequency range
when no RF-field driving. Thus, the higher-order and
fractional DTCs are easier to appear at large f0.
DISCUSSION
In the system, for lower values of f0, the observed integer n-DTC (n = 2 ∼ 4) remained stable against the subtle
perturbations caused by detuning [which induces fluctuations in the Rydberg atom population]. As shown in Fig.
2(a), the detuning interval for the appearance of the 2-
DTC is larger than that for both the 3-DTC and 4-DTC.
In our system, the emergence of the discrete time translation symmetry occurs over a limited frequency range,
and it is fragile at both lower and higher oscillation frequencies with respective to the driving frequency. In the
theoretical model, all parameters can be controlled arbitrarily and there is no limitation for oscillation frequency
of the DTC. However, in practical systems, several parameters are fixed; for instance, the interaction strength,
the lifetime of Rydberg atoms, and the frequency interval
between Rydberg sublevels. These parameters establish
the boundary conditions of the Lindblad master equation, subsequently influencing the dynamical evolution
conditions under which the transition from the normal
regime to the time translation symmetry breaking regime
occurs. We cannot locate visible stability within any detuning range for higher-order n-DTCs with n > 4 at
f0 = 2π × 10 kHz. However, higher integer n-DTCs with
n > 4 can be found more easily at higher values of f0.
The observed higher-order integer n-DTCs may have potential applications in quantum information science and
technology because these DTCs provide a method to establish a versatile bridge for a frequency transducer from
high frequency to low frequency.
In summary, we have presented an experimental observation of higher-order and fractional DTCs in a periodic
Floquet-driven Rydberg atomic gas. The interplay between the driving field and the interactions between the
Rydberg atoms leads to the emergence of rich time trans-
5
lation symmetry breaking. Phase transitions between the
adjacent integer DTCs were observed, where the discrete
time translation symmetry of the system acts as a further breakage, displaying a full dynamics of symmetry
breaking. These experimental results confirm previous
theoretical predictions [25–28, 31–33]. Investigation of
the higher-order and fractional DTCs in the Rydberg
atom system promotes the theory of the DTCs, and opens
new avenues for exploration of the rich landscape of time
translation symmetry breaking in driven quantum systems.
METHODS
Experimental details
The experiment is based on three-photon EIT scheme
to prepare and measure the populations of Caesium Rydberg atoms. The laser system consists of the probe, dressing and coupling lasers. The probe laser (852 nm) is splitted into a reference and a probe, which are focused into
a 7-cm glass cell with 1/e2
-waist radius of approximately
200 µm and couples the ground state

6S1/2, F = 4
to
the intermediate state

6P3/2, F = 5
. The dressing laser
(1470 nm) is focused into the cell with 1/e2
-waist radius
of approximately 500 µm and couples the two intermediate states

6P3/2, F = 5
and

7S1/2, F = 4
. The coupling laser (780 nm, 1/e2
-waist radius of approximately
500µm) drives the transition from

7S1/2, F = 4
to the
Rydberg state

49P3/2, F = 4
. The probe laser is parallel with the reference light, and counterpropagates with
the dressing and the coupling lasers. The use of fourenergy-level structure above 580 nm is to avoid the ionization shielding effect of Caesium atoms in the atomic
vapor cell due to photoelectric ionization. The two 852
nm laser beams are received by a balanced photoelectric
detector for differential amplification measurement. The
glass cell is placed in the center of two parallel copper
electrodes where the distance between the two parallel
copper electrodes is 4 cm. An arbitrary function generator(Rigol DG4000 series) is connected to the electrode
plates to generate the RF electric field required for the
experiment.
Mean field approximation
Because the number of Rydberg atoms N in our experimental system is high and because of the thermal
motion of the atoms, we can ignore the correlations between the atoms. Simultaneously, the interactions between the atoms can be treated using the mean-field approximation, and the many-body density matrix ρ is decoupled into the tensor products of individual matrices.
The mean field approximation is a valid option for dealing with the DTCs [26]. In the mean field method, the
mean values of the elements of the system density matrix
ρ are governed by the following equations of motion:
∂
∂tρR1R1 = i
Ω
2
(ρgR1 − ρR1g) − γρR1R1
,
∂
∂tρR2R2 = i
Ω
2
(ρgR2 − ρR2g) − γρR2R2
,
∂
∂tρgR1 = i
Ω
2
(ρR1R1 + ρR2R1 − ρgg)
+ i

∆(t) − VMF + i
γ
2

ρgR1
,
∂
∂tρgR2 = i
Ω
2
(ρR2R2 + ρR1R2 − ρgg)
+ i

∆(t) + δ − VMF + i
γ
2

ρgR2
,
∂
∂tρR1R2 = i
Ω
2
(ρgR2 − ρR1g) − i(δ − iγ) ρR1R2
,
(3)
where VMF = V (ρR1R1 + ρR2R2
) is the mean field shift,
and we set the effective Rabi frequency Ω1 = Ω2 = Ω
here. Here, we treat a simplified model by using same
interaction Vij = V by ignoring the difference between
different sublevels of Rydberg atoms. By solving the
equations above, we can obtain the time response of the
system and can also obtain the Fourier spectrum via discrete Fourier transformation. We look for the types of
stationary state that evolve periodically over a long time
period, and the evolution exhibits Zn symmetry (n ≥ 2),
where n can be both an integer and a fraction. The
results of the numerical calculations are in the Supplementary Note 1 and 2.
DATA AVAILABILITY
The data generated in this study have
been deposited in the Zenodo database
(https://doi.org/10.5281/zenodo.13183230).
CODE AVAILABILITY
The custom codes used to produce the results presented in this paper are available from the corresponding
authors upon request.
[1] F. Wilczek, Quantum time crystals, Physical review letters 109, 160401 (2012).
[2] J. Zhang, P. W. Hess, A. Kyprianidis, P. Becker, A. Lee,
J. Smith, G. Pagano, I.-D. Potirniche, A. C. Potter,
6
A. Vishwanath, et al., Observation of a discrete time crystal, Nature 543, 217 (2017).
[3] S. Choi, J. Choi, R. Landig, G. Kucsko, H. Zhou, J. Isoya,
F. Jelezko, S. Onoda, H. Sumiya, V. Khemani, et al., Observation of discrete time-crystalline order in a disordered
dipolar many-body system, Nature 543, 221 (2017).
[4] H. Watanabe and M. Oshikawa, Absence of quantum
time crystals, Physical review letters 114, 251603 (2015).
[5] A. Syrwid, J. Zakrzewski, and K. Sacha, Time crystal
behavior of excited eigenstates, Physical Review Letters
119, 250602 (2017).
[6] B. Huang, Y.-H. Wu, and W. V. Liu, Clean floquet time
crystals: models and realizations in cold atoms, Physical
review letters 120, 110603 (2018).
[7] Z. Gong, R. Hamazaki, and M. Ueda, Discrete timecrystalline order in cavity and circuit qed systems, Physical review letters 120, 040404 (2018).
[8] N. Y. Yao, C. Nayak, L. Balents, and M. P. Zaletel,
Classical discrete time crystals, Nature Physics 16, 438
(2020).
[9] T. Li, Z.-X. Gong, Z.-Q. Yin, H. Quan, X. Yin, P. Zhang,
L.-M. Duan, and X. Zhang, Space-time crystals of
trapped ions, Physical review letters 109, 163001 (2012).
[10] D. V. Else, B. Bauer, and C. Nayak, Floquet time crystals, Physical review letters 117, 090402 (2016).
[11] K. Sacha, Modeling spontaneous breaking of timetranslation symmetry, Phys. Rev. A 91, 033617 (2015).
[12] S. Autti, V. Eltsov, and G. Volovik, Observation of a
time quasicrystal and its transition to a superfluid time
crystal, Physical review letters 120, 215301 (2018).
[13] J. Smits, L. Liao, H. Stoof, and P. van der Straten, Observation of a space-time crystal in a superfluid quantum
gas, Physical review letters 121, 185301 (2018).
[14] A. Pizzi, A. Nunnenkamp, and J. Knolle, Bistability and
time crystals in long-ranged directed percolation, Nature
communications 12, 1061 (2021).
[15] S. Autti, P. J. Heikkinen, J. T. M¨akinen, G. E. Volovik,
V. V. Zavjalov, and V. B. Eltsov, Ac josephson effect
between two superfluid time crystals, Nature Materials
20, 171 (2021).
[16] N. Tr¨ager, P. Gruszecki, F. Lisiecki, F. Groß, J. F¨orster,
M. Weigand, H. G lowi´nski, P. Ku´swik, J. Dubowik,
G. Sch¨utz, et al., Real-space observation of magnon interaction with driven space-time crystals, Physical Review
Letters 126, 057201 (2021).
[17] K. Sacha and J. Zakrzewski, Time crystals: a review,
Reports on Progress in Physics 81, 016401 (2017).
[18] D. V. Else, C. Monroe, C. Nayak, and N. Y. Yao, Discrete time crystals, Annual Review of Condensed Matter
Physics 11, 467 (2020).
[19] P. Kongkhambut, J. Skulte, L. Mathey, J. G. Cosme,
A. Hemmerich, and H. Keßler, Observation of a continuous time crystal, Science 377, 670 (2022).
[20] M. P. Zaletel, M. Lukin, C. Monroe, C. Nayak,
F. Wilczek, and N. Y. Yao, Colloquium: Quantum
and classical discrete time crystals, Reviews of Modern
Physics 95, 031001 (2023).
[21] K. Sacha, Time Crystals, Springer Series on Atomic, Optical, and Plasma Physics (Springer International Publishing, 2020).
[22] H. Keßler, P. Kongkhambut, C. Georges, L. Mathey,
J. G. Cosme, and A. Hemmerich, Observation of a dissipative time crystal, Physical Review Letters 127, 043602
(2021).
[23] D. Vu and S. D. Sarma, Dissipative prethermal discrete time crystal, Physical Review Letters 130, 130401
(2023).
[24] A. Kyprianidis, F. Machado, W. Morong, P. Becker, K. S.
Collins, D. V. Else, L. Feng, P. W. Hess, C. Nayak,
G. Pagano, et al., Observation of a prethermal discrete
time crystal, Science 372, 1192 (2021).
[25] K. Giergiel, A. Kosior, P. Hannaford, and K. Sacha, Time
crystals: analysis of experimental conditions, Physical
Review A 98, 013613 (2018).
[26] K. Giergiel, A. Kuro´s, and K. Sacha, Discrete time quasicrystals, Physical Review B 99, 220303 (2019).
[27] F. M. Surace, A. Russomanno, M. Dalmonte, A. Silva,
R. Fazio, and F. Iemini, Floquet time crystals in clock
models, Physical Review B 99, 104303 (2019).
[28] A. Pizzi, J. Knolle, and A. Nunnenkamp, Period-n
discrete time crystals and quasicrystals with ultracold
bosons, Physical review letters 123, 150601 (2019).
[29] B. Ye, F. Machado, and N. Y. Yao, Floquet phases of
matter via classical prethermalization, Phys. Rev. Lett.
127, 140603 (2021).
[30] A. Pizzi, A. Nunnenkamp, and J. Knolle, Classical
prethermal phases of matter, Physical Review Letters
127, 140602 (2021).
[31] S. P. Kelly, E. Timmermans, J. Marino, and S.-W. Tsai,
Stroboscopic aliasing in long-range interacting quantum
systems, SciPost Physics Core 4, 021 (2021).
[32] A. Pizzi, J. Knolle, and A. Nunnenkamp, Higher-order
and fractional discrete time crystals in clean long-range
interacting systems, Nature communications 12, 2341
(2021).
[33] P. Matus and K. Sacha, Fractional time crystals, Physical
Review A 99, 033626 (2019).
[34] H. Bernien, S. Schwartz, A. Keesling, H. Levine, A. Omran, H. Pichler, S. Choi, A. S. Zibrov, M. Endres,
M. Greiner, et al., Probing many-body dynamics on a
51-atom quantum simulator, Nature 551, 579 (2017).
[35] A. Keesling, A. Omran, H. Levine, H. Bernien, H. Pichler, S. Choi, R. Samajdar, S. Schwartz, P. Silvi,
S. Sachdev, et al., Quantum kibble–zurek mechanism and
critical dynamics on a programmable Rydberg simulator,
Nature 568, 207 (2019).
[36] M. Serbyn, D. A. Abanin, and Z. Papi´c, Quantum manybody scars and weak breaking of ergodicity, Nat. Phys.
17, 675 (2021).
[37] D. Bluvstein, A. Omran, H. Levine, A. Keesling, G. Semeghini, S. Ebadi, T. T. Wang, A. A. Michailidis,
N. Maskara, W. W. Ho, S. Choi, M. Serbyn, M. Greiner,
V. Vuleti´c, and M. D. Lukin, Controlling quantum manybody dynamics in driven Rydberg atom arrays, Science
371, 1355 (2021).
[38] T. E. Lee, H. Haeffner, and M. Cross, Collective quantum
jumps of Rydberg atoms, Phys. Rev. Lett. 108, 023602
(2012).
[39] C. Carr, R. Ritter, C. Wade, C. S. Adams, and K. J.
Weatherill, Nonequilibrium phase transition in a dilute
Rydberg ensemble, Phys. Rev. Lett. 111, 113901 (2013).
[40] D.-S. Ding, H. Busche, B.-S. Shi, G.-C. Guo, and C. S.
Adams, Phase diagram of non-equilibrium phase transition in a strongly-interacting Rydberg atom vapour,
Phys. Rev. X 10, 021023 (2020).
[41] S. Helmrich, A. Arias, G. Lochead, T. Wintermantel,
M. Buchhold, S. Diehl, and S. Whitlock, Signatures of
self-organized criticality in an ultracold atomic gas, Na-
7
ture 577, 481 (2020).
[42] K. Klocke, T. Wintermantel, G. Lochead, S. Whitlock,
and M. Buchhold, Hydrodynamic stabilization of selforganized criticality in a driven Rydberg gas, Physical
Review Letters 126, 123401 (2021).
[43] D.-S. Ding, Z.-K. Liu, B.-S. Shi, G.-C. Guo, K. Mølmer,
and C. S. Adams, Enhanced metrology at the critical
point of a many-body Rydberg atomic system, Nature
Physics 18, 1447 (2022).
[44] F. Gambetta, F. Carollo, M. Marcuzzi, J. Garrahan, and
I. Lesanovsky, Discrete time crystals in the absence of
manifest symmetries or disorder in open quantum systems, Physical review letters 122, 015701 (2019).
[45] D. Ding, Z. Bai, Z. Liu, B. Shi, G. Guo, W. Li, and C. S.
Adams, Ergodicity breaking from rydberg clusters in a
driven-dissipative many-body system, Science Advances
10, eadl5893 (2024).
[46] K. Wadenpfuhl and C. S. Adams, Emergence of synchronization in a driven-dissipative hot rydberg vapor, Phys.
Rev. Lett. 131, 143002 (2023).
[47] X. Wu, Z. Wang, F. Yang, R. Gao, C. Liang, M. K. Tey,
X. Li, T. Pohl, and L. You, Dissipative time crystal in a
strongly interacting rydberg gas, Nature Physics (2024).
[48] S. A. Miller, D. A. Anderson, and G. Raithel, Radiofrequency-modulated rydberg states in a vapor cell, New
Journal of Physics 18, 053017 (2016).
[49] L.-H. Zhang, Z.-K. Liu, B. Liu, Z.-Y. Zhang, G.-C.
Guo, D.-S. Ding, and B.-S. Shi, Rydberg microwavefrequency-comb spectrometer, Phys. Rev. Applied 18,
014033 (2022).
[50] B. Liu, L.-H. Zhang, Z.-K. Liu, Z.-Y. Zhang, Z.-H. Zhu,
W. Gao, G.-C. Guo, D.-S. Ding, and B.-S. Shi, Highly
sensitive measurement of a megahertz rf electric field
with a Rydberg-atom sensor, Phys. Rev. Applied 18,
014045 (2022).
ACKNOWLEDGEMENTS
D.-S.D. thanks for the previous discussions with
Prof. Igor Lesanovsky and Prof. C. Stuart Adams
on time crystals. We acknowledge funding from the
National Key R and D Program of China (Grant No.
2022YFA1404002), the National Natural Science Foundation of China (Grant Nos. U20A20218, 61525504, and
61435011), the Anhui Initiative in Quantum Information Technologies (Grant No. AHY020200), and the Major Science and Technology Projects in Anhui Province
(Grant No. 202203a13010001).
AUTHOR CONTRIBUTIONS
D.-S.D. conceived the idea for the study. B.L.
conducted the physical experiments and developed the
theoretical model. B.L. collected data with assistance
of J.Z, Z.Y.Z., S.Y.S., Q.L. and H.C.C., discussed data
with L.H.Z., Y.M., T.Y.H., Q.F.W. and B.S.S. The
manuscript was written by D.-S.D and B.L. The research
was supervised by D.-S.D. All authors contributed to
discussions regarding the results and the analysis contained in the manuscript.
COMPETING INTERESTS
The authors declare no competing interests.
SUPPLEMENTARY NOTE 1: INTEGER DTCS:
2-DTC, HIGHER-ORDER DTCS
By varying the parameters, the system can be tuned
into the DTC regime in which the response of the Rydberg atom population is subharmonic to the driving
frequency. By scanning the detuning ∆ from -2.92γ to
-22.35γ, we plotted the phase map of the Fourier spectrum of the Rydberg atom populations ρR1R1
and ρR2R2
;
the results are shown in Supplementary Fig. 6(a) and
Supplementary Fig. 6(b), respectively. There are subharmonic peaks in the Fourier spectrum, we find that
both Rydberg atom populations, i.e., ρR1R1
and ρR2R2
,
go through the stable phases from 2-DTC to 4-DTC [exhibiting Z2 to Z4 symmetry]. The n-DTCs with n > 2
(i.e., beyond period doubling) are called the higher-order
DTCs. The results of these investigations of the higherorder DTCs are consistent with those of previous studies [30, 32].
SUPPLEMENTARY NOTE 2: BIFURCATION OF
2-DTC AND FRACTIONAL DTCS
Furthermore, we set the system into the bifurcation
regime by changing the parameters δ, Ω1,2, and ∆0, and
then recording the response of the Rydberg atom population ρR2R2
. The calculated results are presented in Supplementary Fig. 7(a), which shows the phase diagram of
the Fourier spectrum of ρR2R2
. When ∆0 is increased
from -7.04γ to -9.36γ, the response is normally harmonic
with respect to the driving frequency in the harmonic
regime. By increasing ∆0 further, the response becomes
subharmonic to the driving frequency, as indicated by the
series of bright lines within the range f < f0 in the phase
diagram. In the subharmonic regime, we can observe
numerous stationary oscillation states, which are manifested as frequency peaks of 2-DTC, the higher-order
4-DTC, and a series of fractional DTCs.
When the system changes state between the distinct
integer DTCs, this change is accompanied by discrete
time translation symmetry breaking, and a fractional
time translation symmetry then appears. This can be
seen in Supplementary Fig. 7(a), in which the response
for ρR2R2
goes through the phase of 2-DTC and its bifurcation into a series of stable fraction DTCs in the
subharmonic regime. In this scenario, the discrete time
8
translation symmetry of the phase of the 2-DTC is broken into numerous fractional Zn symmetries [see the visible fractional n-DTCs with n = 2.25, 2.36, and 2.42 in
Supplementary Fig. 7(a)]. These theoretical results are
consistent with previously reported theories [32, 33].
SUPPLEMENTARY NOTE 3: DTCS VERSUS RF
FREQUENCY AND INTENSITY
To validate the role of RF-field in our model, we compare the theoretical simulations and experimental observations. We calculate the phase map of the population
ρR2R2 versus detuning δ (which corresponds to the frequency of RF field) and Rabi frequency Ω (which has
relation to the intensity of RF-field), as given in Supplementary Fig. 8(a) and Supplementary Fig. 8(c). From
Supplementary Fig. 8(a), we find that the order of DTCs
changes against different detuning δ intervals, with similar behaviour to the experimental results given in Supplementary Fig. 8(b). By increasing Rabi frequency Ω, the
system changes from 2-DTC to no-DTC, see the theoretical and experimental results in Supplementary Fig. 8(c)
and Supplementary Fig. 8(d). The consistence between
theoretical prediction and the experimental observations
confirms effectiveness of our model.
SUPPLEMENTARY NOTE 4: RF-FIELD
INDUCED SHIFT
When the frequency of the applied RF electric field is
lower than 2π×10 MHz, the interaction between the RF
electric field and the Rydberg atoms is nonresonant, and
this condition results in an energy shift. For an RF field
of E(t) = ERFsin(ωt) with frequency ω, the energy shift
is ∆E = −
1
2
αE2
(t), where α is the polarizability of the
Rydberg states. We consider the time-averaged value of
the energy shift and if we ignore the rapid oscillations of
the RF electric field, we can then obtain:
⟨∆E⟩ =

−
1
2
αE2
RFsin2
(ωt)
= −
1
4
αE2
RF (4)
This energy shift causes an increase in the detuning between the Rydberg energy level and the ground state.
Therefore, when an external RF electric field is applied,
the detuning will turn into ∆0 = −
1
4
αE2
RF.
In the experiment, we scanned the electric field
strength within the range from 0 ∼ 1.75 V/cm and
obtained the three-photon electromagnetically-induced
transparency (EIT) spectrum of the system, as shown
in Supplementary Fig. 9. The EIT spectral peak shifts
gradually with increasing applied electric field strength.
The dashed black line is the fitting function, which shows
that the shift in the peak EIT satisfies a square relationship with the electric field strength, as calculated theoretically. In the experiment, the electric field just causes
an ac Stark shift of energy level as the intensity of rf-field
is small and the sideboards can be ignored, which leads
to a shift of the EIT resonance peak.
SUPPLEMENTARY NOTE 5: MELTING EFFECT
OF 4-DTC
In the experiment, we observed a gradual disappearance of the higher-order DTCs at a small driving frequency f0, e.g., f0 = 2π×10 kHz. For the results shown
in Supplementary Fig. 2(a) in the main text, when the
detuning ∆ > −2π × 10.8 MHz, the system breaks the
short-range temporal order into a long-range temporal
order as the frequency of the first peak decreases. In
Supplementary Fig. 10(a)-(d), we can see that the first
peak frequency decreases from 0.25f0 to 0.138f0 because
the range of the temporal order becomes longer. The
states in these longer-range temporal orders are not immune to the increase in ∆ [see also Supplementary Fig.
2(a) in the main text], and thus this change does not
result in robust DTCs.
In addition, the shorter-range temporal order is lost,
as shown by the reduced magnitude of the second peak
[indicated by the red dashed circles in Supplementary
Fig. 10(a-d)]. In Supplementary Fig. 10(c), there are
no peaks within the frequency range from 2π×2.5 kHz
∼ 2π×7.5 kHz, and this corresponds to the destruction
of the temporal orderliness. These gradually disappearing parts of the subharmonic response to periodic driving are regarded as the signature of the melting of the
DTC order [20]. In addition, the temporal orderliness is
retrieved when the detuning ∆ is increased further [see
Supplementary Fig. 2(b) in main text]; in this scenario,
the orderliness of the 4-DTC is reproduced. This process
somehow shows the process of melting and solidification
of the 4-DTC.
9
|g>
(a)
Ω
γ
∆(t)
|R >2
|R >1
(b)
z
y
x
Driven
Dissipation RF-field
Long-range interaction (c)
Fourier Spectrum
0.0
0.5
1.0
1.5
2.0
2.5
0 0.5 1 0.0
0.5
1.0
Frequency ( )
0.0
0.5
1.0
1.5
2.0
Amplitude (arb. units)
Periodic driving
γ
f
0
f
0 /2
f
0
f
0 /3 (c3)
(c2)
(c1)
0.5
1.0
1.5
2.0
Population (arb. units)0.5
1.0
1.5
2.0
0.0
0.5
1.0
1.5
2.0
0.0
2.5 3T
2T
T
25.6 28.2 30.8 33.4 36.0 38.6
Time (γt)
1 Ω2
δ +∆(t)
Figure 1. Physical model of DTC. (a) Energy level diagram, which includes a ground state |g⟩ and Rydberg states |R1⟩ and
|R2⟩ (with a decay rate of γ). A laser drives the ground state |g⟩ and Rydberg states |R1⟩ and |R2⟩ with respective detuning
∆(t) and δ + ∆(t), in which δ is the interval between |R1⟩ and |R2⟩. ∆(t) is the detuning between laser beam and the Rydberg
state |R1⟩, which is modified by an external pulsed radio-frequency (RF) field. (b) Physical diagram containing driven and
dissipation Rydberg atoms and the driving RF field. The red transparent lines between Rydberg atoms indicate the long-range
interactions. (c) Theoretical simulation of DTCs. The square wave-shaped line shows the time sequence for the external field.
The left column (c1)-(c3) represents the time flows of the Rydberg atom population ρR2R2 under various conditions: [V =0
(with no interaction), Ω1,2 = 4.49γ, ∆ = 0, ∆0 = -12.18γ, δ = 10.34γ for the black line], [V = -20.51γ, Ω1,2 = 4.49γ, ∆ =
0, ∆0 = -12.18γ, δ = 10.34γ for the blue line], and [V = -20.51γ, Ω1,2 = 4.49γ, ∆ = 0, ∆0 = -17.95γ, δ = 10.34γ for the red
line]. The right column images show the corresponding Fourier spectra. During this process, the driving frequency f0 = 1.28γ.
10
Time t (ms)
0.0 0.2 0.4 0.6 0.8 1.0
0.2
0.0
0.1
0.2
0.0
-0.1
3T
2T
ƒ (2�×kHz)
0 5 10
-2
-5
-3
-4
 0
-3
-1
-2
 0
-3
-1
-2
-4
Amplitude (arb. units)
Transmission (arb. units)
0.0
0.1
-0.1
-0.2
RF-field
Fourier Spectrum
T
f
0 /2
f
0 /3
f
0
Frequency ƒ (2
�×kHz)
0
5
10
15
20
(b) 0
-1
-2
-3
-4
-5
-8.65
Detuning ∆ (2�×MHz)
-17.35 -13.00 -4.30 0.05
(a)
2-DTC 3-DTC 4-DTC
(a1)
(a2)
(a3)
4-DTC 3-DTC 2-DTC
(a4)
(a5)
(a6)
Figure 2. Observation of higher-order DTCs. In the experiment, when we drive the system using a pulsed period T of
the RF field, we observe subharmonic responses that indicate that the probe transmission oscillates with a period that is an
integer multiple of T. (a) Measured transmission of the system under different detunings of ∆ = -2π×24.25 MHz (a1), ∆
= -2π×14.37 MHz (a2), and ∆ = -2π×13.15 MHz (a3) [where the frequency offset here is induced by the distinctive ERF in
this dataset], which display different transmission pattern types. (a4) is the measured Fourier spectrum with no subharmonic
response. (a5) and (a6) show subharmonic peaks that mark the n-DTCs with n = 2 and 3, respectively. These spectra contain
an integer multiple of T, thus revealing their distinct DTCs. The right column in (a) corresponds to the Fourier spectrum (with
a logarithmic scale on the vertical axis), in which the blue and red datasets were measured during 10 multiple experimental
trials. Here, the frequency of the RF field is ω = 2π × 7.1 MHz and its strength ERF is 0.30 V/cm. (b) Measured phase map
of the Fourier spectrum versus the detuning ∆ under the driving field frequency condition of f0 = 2π × 10 kHz. The 2-DTC,
3-DTC, and 4-DTC are indicated by the dotted frames. The color bar represents the Fourier transform intensity. In these data
sets, the frequency of the RF field is ω = 2π ×7.1 MHz and the electric field strength ERF is 0.31 V/cm. The dataset presented
here was measured from 10 multiple experimental trials.
11
(a)
(c) (d)
(b) 9-DTC
14-DTC
Frequency ƒ (2π×kHz)
Frequency ƒ (2π×kHz)
0
-1
-2
-3
-4
-5
-17.90
1.6
28.0
54.4
80.8
107.2
-13.55 -9.20 -4.85 -0.50
2π ( ƒ
y
c
n
e
uq
er F ) z
H
k
×
Detuning ∆ (2π×MHz)
-10.46
1.6
54.4
107.2
160.0
-8.28 -6.10 -3.92 -1.74
0
-1
-2
-3
-4
-5
Detuning ∆ (2π×MHz)
0
-1
-2
-3
-4
-5
-6
1.6 28.0 54.4 80.8 107.2
0
-1
-2
-3
-4
-5
1.6 54.4 107.2 160.0
(arb. units) e
d
util p
m
A (arb. units) e
d
util p
m
A
2π ( ƒ
y
c
n
e
uq
er F ) z
H
k
×
f
0
f
0
f /90
f /14 0
f
f
0
0
bifurcation
Figure 3. Higher-n integer DTCs. Measured phase maps of the Fourier spectrum at f0 = 2π × 100 kHz (a) and at
f0 = 2π × 150 kHz (c). The frequency of the RF field was set at ω = 2π × 7.1 MHz in (a) and at ω = 2π × 5.8 MHz in (c).
The electric field strength ERF is 0.705 V/cm in (a) and 0.75 V/cm in (c). The dotted frame in (a) highlights a bifurcation
effect. The color bar represents the Fourier transform intensity. (b) represents the Fourier spectrum when ∆ = −2π × 12.24
MHz, which shows a 9-DTC signature. (d) presents the Fourier spectrum with ∆ = −2π × 6.11 MHz, which corresponds to
the features of a 14-DTC. The datasets presented here were measured from five multiple experimental trials for high visibility.
12
0
-1
-2
-3
-4
-5
-6
2( ƒ
y
c
n
e
u
q
er F
� ) z
H
k
×
2.9
5.0
0.0
2.9
7.1
9.2
-12.35
Detuning ∆ (2�×MHz)
-13.23 -12.79 -11.91 -11.47
(arb. units) e
d
util p
m
A (arb. units) e
d
util p
m
A
0
-1
-2
-3
-4
-5
Frequency ƒ (2�×kHz)
0.8 2.9 5 7.1 9.2
0
-1
-2
-3
-4
-5
Frequency ƒ (2�×kHz)
0.8 2.9 5 7.1 9.2 9.2
Frequency ƒ (2�×kHz)
0.8 2.9 5 7.1 9.2
Frequency ƒ (2�×kHz)
0.8 2.9 5 7.1
(b) (c)
(d) (e)
ωd
A B C
∆ = -2�×12.8 MHz ∆ = -2�×12.4 MHz
∆ = -2�×12.2 MHz ∆ = -2�×11.7 MHz
2( ωd � ) z
H
k
×
(a)
Figure 4. Phase transition. (a) Phase maps of 2-DTC, 3-DTC, and their transitions. There are three regimes here, marked
A, B, and C in lower plane of (a). In upper plane of (a), the red line is plotted using a fitting function of ωd =
p
(∆ − ∆c)/a,
where a = 0.046 Hz−1
and ∆c = -2π×12.44 MHz. The blue data points are the average of five replicate measurements and
the error bars represent the standard deviation. During this process, the driving frequency was set at f0 = 2π×10 kHz. The
color bar represents the Fourier transform intensity. (b) Fourier spectrum at ∆ = -2π×12.8 MHz used to describe the 2-DTC
phase. (c), (d) Fourier spectra of the intermediate states between 2-DTC and 3-DTC, where these spectra consist of a series
of intermediate states. (e) shows the Fourier spectrum of the 3-DTC response. The distance between the two peaks in the
transition regime is marked using ωd. The datasets presented here were measured from 50 multiple experimental trials to obtain
high-resolution phase maps.
13
0.61
4.68
8.75
12.82
16.89
-4.55
-2.505 -2.070 -1.635 -1.200 -0.765
-3.68 -2.81 -1.94 -1.07 -0.20 6.71
0
-1
-2
-3
-4
7.73 9.77
8.75
11.81
10.79
13.85
12.83
15.89
14.87
0.3
5.2
10.1
15.0
8.14 10.10 12.06 13.02
0.61
4.68
8.75
12.82
16.89
0
-1
-2
-3
-4
0
-1
-2
-3
0
-1
-2
-3
0
-1
-2
-3
-4
-1
-2
-3
-4
Frequency ƒ (2�×kHz)
 ƒ (2
�×kHz) ƒ (2
� )z
H
k
×
2
� ( ƒ )z
H
k
×
-3.728 -3.554 -3.380 -3.206 -3.032
Detuning ∆ (2�×MHz)
ƒ = 2�×50 kHz
ƒ = 2�×60 kHz
ƒ = 2�×40 kHz
6-DTC
5-DTC
4-DTC
5-DTC
4-DTC
3-DTC
4-DTC
3-DTC
(d)
(e)
(f)
(a)
(b)
(c)
-DTC
-DTC
29
125
-DTC
29
100
2
11
f 0 /5 f 0 /6
f 0 /4
f 0 /5
f 0 /4 f 0 /3
2f 0 /11
29f 0 /125
29f 0 /100
0
0
0
(arb. units) e
d
util p
m
A (arb. units) e
d
util p
m
A (arb. units) e
d
util p
m
A
Figure 5. Fractional DTCs. (a)-(c) Measured phase maps of Fourier spectra with different driving frequencies of f0 = 2π×40
kHz, f0 = 2π×50 kHz, and f0 = 2π×60 kHz, respectively. (d) Fourier spectra of the higher-order n-DTCs with integers n =
6, 5, and of the fractional n-DTCs with n = 11/2. (e) Fourier spectra of the higher-order n-DTCs with integers n = 5, 4,
and of the fractional n-DTCs with n = 125/29. (f) Fourier spectra of the higher-order n-DTCs with integers n = 3, 4, and
of the fractional n-DTCs with n = 100/29. The datasets presented here were measured from five multiple experimental trials
for high visibility. Here, the fractional frequencies are the measured frequencies at the peak in Fourier spectrum. For instance,
the value of 0.182f 0 shown in (a) corresponds to 2/11f 0; the value of 0.232f 0 in (b) corresponds to 29/125f 0; and the value of
0.29f 0 in (c) corresponds to 29/100f 0. These values—0.182f 0, 0.232f 0, and 0.29f 0—are straightforward to be identified in the
Fourier spectrum.
14
0.0
0.5
1.0
Frequency
f
(f
0
)
2-DTC
3-DTC
4-DTC (b) 1
0
0.0
0.5
1.0
Frequency
f
(f
0
)
2-DTC 2-DTC
3-DTC
4-DTC (a) 1
0
-2.92 -9.39 -15.87 -22.35
-2.92 -9.39 -15.87 -22.35
Detuning ∆ (γ)
Detuning ∆ (γ)
Figure 6. Theoretically simulated phase maps. Calculated Fourier spectra of the Rydberg atom population ρR1R1
(a) and
ρR2R2
(b) with parameters V = -22.54γ, Ω = 5.62γ, δ = 11.69γ, and ∆0 = 9.72γ. In these results, the 2-DTC, 3-DTC, and
4-DTC phases are indicated using green arrows. The frequencies corresponding to these DTCs are f = f0/2, f0/3, and f0/4,
where f0 = 1.41γ is the driving frequency. The color bar represents the Fourier transform intensity.
15
-7.04 -11.26 -15.49 -19.72
0.0
0.5
1.0
Frequency
f
(f
0
)
2-DTC
4-DTC
2.25-DTC
2.36-DTC
2.42-DTC
Harmonic Regime Subharmonic Regime
0.2
0.4
0.6
0.8
1.0
ƒ (ƒ0
)
0.0 0.2 0.4 0.6 0.8 1.0
ƒ (ƒ0
)
0.0 0.2 0.4 0.6 0.8 1.0
ƒ (ƒ0
)
0.0 0.2 0.4 0.6 0.8 1.0
ƒ (ƒ0
)
0.0 0.2 0.4 0.6 0.8 1.0
(a)
(b) (c) (d) (e)
ƒ0 ƒ0
/2 ƒ0
/2.36 ƒ0
/2.42
∆0
 = -7.75γ ∆0
 = -11.97γ ∆0
 = -16.06γ ∆0
 = -17.32γ
1
0
2-DTC
Integer DTCs Fractional DTCs
Detuning ∆0
 (γ)
Amplitude (arb. units
)
Figure 7. Bifurcation of 2-DTC and fractional DTCs. (a) Calculated phase map of the population of the Rydberg atom
ρR2R2 with parameters V = -22.54γ, Ω1,2 = 5.63γ, δ = 10.99γ, and ∆ = 0. The white dashed line separates the harmonic and
subharmonic regimes. Here, f0 = 1.41γ is the driving frequency. The red dashed lines indicate the regime for appearance of
the fractional DTCs. This theoretical phase diagram shows complex phases, including n-DTC phases with integers n = 2 and
4, and several fractional DTCs. The color bar represents the Fourier transform intensity. (b) Fourier spectrum in the harmonic
regime. (c)-(e) Fourier spectra, where the first peaks correspond to the phases of n-DTC with n = 3, n = 2.36, and n = 2.42,
respectively.
16
8.45 10.28 12.21 14.08
0.0
0.5
1.0
(a) 1
0
Detuning δ (γ)
5.28 7.39 8.80 11.62
0.0
0.5
1.0
(c) 1
0
Rabi frequency Ω (γ)
Theory Theory
5.0
1.58
28.03
54.48
80.93
107.38
6.0 7.0 8.0 9.0 10.0
Frequency ω (2π×MHz)
1
0
Frequency f (2π×kHz)
(b) (d) 1
0
1.0
61.44
40.96
20.48
0.00
2.0 3.0 4.0 5.0
Voltage U (V)
Experiment Experiment Frequency f (2π×kHz)
Frequency
f
(f
0
)
Frequency
f
(f
0
)
Figure 8. DTCs versus RF frequency and intensity. Calculated phase map of the population of the Rydberg atom ρR2R2
versus detuning δ (a) and Rabi frequency Ω (c). For simulating results in (a), we set the parameters V = -22.54γ, Ω = 5.28γ;
For simulating results in (b), we set the parameters V = -22.54γ, δ = 10.42γ. Measured phase map versus the frequency of
RF-field ω (b) [with parameters of U = 1.2 V and f0 = 100 kHz] and the voltage of RF-field U (d) [with ω = 2π × 7.1 MHz
and f0 = 50 kHz].
-44 -54
-26
-8
1
0
10
28
46
64 54
0.0 0.5 1.0 1.5
Electric field ERF (V/cm)
(a) (b)
0.0 0.5 1.0 1.5
Electric field ERF (V/cm)
-36
-18
0
18
36
ω = 2 ω = 2�×8.1 MHz �×7.1 MHz Detuning ∆ (2π×MHz)
Detuning ∆ (2π×MHz)
Figure 9. RF field-induced shift. EIT spectra of the Rydberg atoms in the 0 ∼ 1.75 V/cm electric field strength range, at
the frequencies of ω = 2π × 7.1 MHz in (a) and ω = 2π × 8.1 MHz in (b).
17
Frequency ƒ (ƒ0 Frequency ƒ (ƒ ) 0 Frequency ƒ (ƒ ) 0
)
0.0 0.5 1.0 0.0 0.5 1.0 0.0 0.5 1.0 0.0 0.5 1.0
-5.0
-5.5
-6.0
-6.5
-7.0
-7.5
-8.0
-8.5
(a)
0.25ƒ0
(b) (c) (d)
Frequency ƒ (ƒ0
)
4-DTC
0.218ƒ0 0.188ƒ0 0.138ƒ0
Amplitude (arb. units)
Figure 10. Melting effect. (a)-(d) Measured Fourier spectra at ∆ = −2π ×10.8 MHz ∼ ∆ = −2π ×8.65 MHz. The frequency
of the RF field is f0 = 2π×10 kHz. (a) represents the higher-order n-DTC with n = 4. (b)-(d) are the measured Fourier
spectra, where the first peaks have frequencies of 0.218f0, 0.188f0, and 0.138f0, respectively. The red dashed circles illustrate
the missing frequency peaks. The data presented here were measured from 200 multiple experimental trials for high visibility.