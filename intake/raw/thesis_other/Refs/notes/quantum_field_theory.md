 PDF To Markdown Converter
Debug View
Result View
Quantum Field Theory
Quantum Field Theory
Mark Srednicki
University of California, Santa Barbara
mark@physics.ucsb.edu
©c 2006 by M. Srednicki
All rights reserved.
To my parents
Casimir and Helen Srednicki
with gratitude

Contents
Preface for Students
Preface for Instructors
Acknowledgments
I Spin Zero
1 Attempts at relativistic quantum mechanics
2 Lorentz Invariance (prerequisite: 1)
3 Canonical Quantization of Scalar Fields (2)
4 The Spin-Statistics Theorem (3)
5 The LSZ Reduction Formula (3)
6 Path Integrals in Quantum Mechanics
7 The Path Integral for the Harmonic Oscillator (6)
8 The Path Integral for Free Field Theory (3, 7)
9 The Path Integral for Interacting Field Theory (8)
10 Scattering Amplitudes and the Feynman Rules (5, 9)
11 Cross Sections and Decay Rates (10)
12 Dimensional Analysis with ̄h=c= 1(3)
13 The Lehmann-K ̈all ́en Form of the Exact Propagator (9)
14 Loop Corrections to the Propagator (10, 12, 13)
15 The One-Loop Correction in Lehmann-K ̈all ́en Form (14)
16 Loop Corrections to the Vertex (14)
17 Other 1PI Vertices (16)
18 Higher-Order Corrections and Renormalizability (17)
19 Perturbation Theory to All Orders (18)
20 Two-Particle Elastic Scattering at One Loop (19)
21 The Quantum Action (19)
22 Continuous Symmetries and Conserved Currents (8)
23 Discrete Symmetries:P,T,C, andZ (22)
24 Nonabelian Symmetries (22)
25 Unstable Particles and Resonances (14)
26 Infrared Divergences (20)
27 Other Renormalization Schemes (26)
28 The Renormalization Group (27)
29 Effective Field Theory (28)
30 Spontaneous Symmetry Breaking (21)
31 Broken Symmetry and Loop Corrections (30)
32 Spontaneous Breaking of Continuous Symmetries (22, 30)2
II Spin One Half
33 Representations of the Lorentz Group (2)
34 Left- and Right-Handed Spinor Fields (3, 33)
35 Manipulating Spinor Indices (34)
36 Lagrangians for Spinor Fields (22, 35)
37 Canonical Quantization of Spinor Fields I (36)
38 Spinor Technology (37)
39 Canonical Quantization of Spinor Fields II (38)
40 Parity, Time Reversal, and Charge Conjugation (23, 39)
41 LSZ Reduction for Spin-One-Half Particles (5, 39)
42 The Free Fermion Propagator (39)
43 The Path Integral for Fermion Fields (9, 42)
44 Formal Development of Fermionic Path Integrals (43)
45 The Feynman Rules for Dirac Fields (10, 12, 41, 43)
46 Spin Sums (45)
47 Gamma Matrix Technology (36)
48 Spin-Averaged Cross Sections (46, 47)
49 The Feynman Rules for Majorana Fields (45)
50 Massless Particles and Spinor Helicity (48)
51 Loop Corrections in Yukawa Theory (19, 40, 48)
52 Beta Functions in Yukawa Theory (28, 51)
53 Functional Determinants (44, 45)
III Spin One
54 Maxwell’s Equations (3)
55 Electrodynamics in Coulomb Gauge (54)
56 LSZ Reduction for Photons (5, 55)
57 The Path Integral for Photons (8, 56)
58 Spinor Electrodynamics (45, 57)
59 Scattering in Spinor Electrodynamics (48, 58)
60 Spinor Helicity for Spinor Electrodynamics (50, 59)
61 Scalar Electrodynamics (58)
62 Loop Corrections in Spinor Electrodynamics (51, 59)
63 The Vertex Function in Spinor Electrodynamics (62)
64 The Magnetic Moment of the Electron (63)
65 Loop Corrections in Scalar Electrodynamics (61, 62)
66 Beta Functions in Quantum Electrodynamics (52, 62)
67 Ward Identities in Quantum Electrodynamics I (22, 59)
68 Ward Identities in Quantum Electrodynamics II (63, 67)
69 Nonabelian Gauge Theory (24, 58)
70 Group Representations (69)
71 The Path Integral for Nonabelian Gauge Theory (53, 69)
72 The Feynman Rules for Nonabelian Gauge Theory (71)
73 The Beta Function in Nonabelian Gauge Theory (70, 72)
74 BRST Symmetry (70, 71)
75 Chiral Gauge Theories and Anomalies (70, 72)
76 Anomalies in Global Symmetries (75)
77 Anomalies and the Path Integral for Fermions (76)
78 Background Field Gauge (73)
79 Gervais–Neveu Gauge (78)
80 The Feynman Rules forN×N Matrix Fields (10)
81 Scattering in Quantum Chromodynamics (60, 79, 80)
82 Wilson Loops, Lattice Theory, and Confinement (29, 73)
83 Chiral Symmetry Breaking (76, 82)
84 Spontaneous Breaking of Gauge Symmetries (32, 70)
85 Spontaneously Broken Abelian Gauge Theory (61, 84)
86 Spontaneously Broken Nonabelian Gauge Theory (85)
87 The Standard Model: Gauge and Higgs Sector (84)
88 The Standard Model: Lepton Sector (75, 87)
89 The Standard Model: Quark Sector (88)
90 Electroweak Interactions of Hadrons (83, 89)
91 Neutrino Masses (89)
92 Solitons and Monopoles (84)
93 Instantons and Theta Vacua (92)
94 Quarks and Theta Vacua (77, 83, 93)
95 Supersymmetry (69)
96 The Minimal Supersymmetric Standard Model (89, 95)
97 Grand Unification (89)
Bibliography
8
Preface for Students
Quantum field theory is the basic mathematical language that is used to
describe and analyze the physics of elementary particles. The goal of this
book is to provide a concise, step-by-step introduction to this subject, one
that covers all the key concepts that are needed to understand the Standard
Model of elementary particles, and some of its proposed extensions.
In order to be prepared to undertake the study of quantum fieldtheory,
you should recognize and understand the following equations:

dσ
dΩ
=|f(θ,φ)|^2
a†|n〉=
√
n+1|n+1〉
J±|j,m〉=
√
j(j+1)−m(m±1)|j,m± 1 〉
A(t) =e+iHt/ ̄hAe−iHt/ ̄h
H=pq ̇−L
ct′=γ(ct−βx)
E= (p^2 c^2 +m^2 c^4 )^1 /^2
E=−A ̇/c−∇φ
This list is not, of course, complete; but if you are familiar with these
equations, you probably know enough about quantum mechanics, classical
mechanics, special relativity, and electromagnetism to tackle the material
in this book.
Quantum field theory has a reputation as a subject that is hardto
learn. The problem, I think, is not so much that its basic ingredients are
unusually difficult to master (indeed, the conceptual shift needed to go
from quantum mechanics to quantum field theory is not nearly as severe
as the one needed to go from classical mechanics to quantum mechanics),
but rather that there are alotof these ingredients. Some are fundamental,
but many are just technical aspects of an unfamiliar form of perturbation
theory.
In this book, I have tried to make the subject as accessible tobeginners
as possible. There are three main aspects to my approach.
Logical development of the basic concepts.This is, of course, very differ-
ent from the historical development of quantum field theory,which, like the
historical development of most worthwhile subjects, was filled with inspired
guesses and brilliant extrapolations of sometimes fuzzy ideas, as well as its
fair share of mistakes, misconceptions, and dead ends. Noneof that is in
this book. From this book, you will (I hope) get the impression that the

9
whole subject is effortlessly clear and obvious, with one step following the
next like sunshine after a refreshing rain.
Illustration of the basic concepts with the simplest examples. In most
fields of human endeavor, newcomers are not expected to do themost de-
manding tasks right away. It takes time, dedication, and lots of practice to
work up to what the accomplished masters are doing. There is no reason to
expect quantum field theory to be any different in this regard. Therefore,
we will start off analyzing quantum field theories that are notimmediately
applicable to the real world of electrons, photons, protons, etc., but that
will allow us to gain familiarity with the tools we will need,and to practice
using them. Then, when we do work up to “real physics”, we willbe fully
ready for the task. To this end, the book is divided into threeparts: Spin
Zero, Spin One Half, and Spin One. The technical complexities associated
with a particular type of particle increase with its spin. Wewill therefore
first learn all we can about spinless particles before movingon to the more
difficult (and more interesting) nonzero spins. Once we get tothem, we
will do a good variety of calculations in (and beyond) the Standard Model
of elementary particles.
User friendliness.Each of the three parts is divided into numerous sec-
tions. Each section is intended to treat one idea or concept or calculation,
and each is written to be as self-contained as possible. For example, when
an equation from an earlier section is needed, I usually justrepeat it, rather
than ask you to leaf back and find it (a reader’s task that I’ve always found
annoying). Furthermore, each section is labeled with its immediate pre-
requisites, so you can tell exactly what you need to have learned in order
to proceed. This allows you to construct chains to whatever material may
interest you, and to get there as quickly as possible.
That said, I expect that most readers of this book will encounter it as
the textbook in a course on quantum field theory. In that case,of course,
your reading will be guided by your professor, who I hope willfind the
above features useful. If, however, you are reading this book on your own,
I have two pieces of advice.
The first (and most important) is this: find someone else to read it with
you. I promise that it will be far more fun and rewarding that way; talking
about a subject to another human being will inevitably improve the depth
of your understanding. And you will have someone to work withyou on
the problems. (As with all physics texts, the problems are a key ingredient.
I will not belabor this point, because if you have gotten thisfar in physics,
you already know it well.)
The second piece of advice echoes the novelist and Nobel laureate
William Faulkner. An interviewer asked, “Mr. Faulker, someof your read-
ers claim they still cannot understand your work after reading it two or

10
three times. What approach would you advise them to adopt?” Faulkner
replied, “Read it a fourth time.”
That’s my advice here as well. After the fourth attempt, though, you
should consider trying something else. This is, after all, not the only book
that has ever been written on the subject. You may find that a different
approach (or even the same approach explained in different words) breaks
the logjam in your thinking. There are a number of excellent books that
you could consult, some of which are listed in the Bibliography. I have also
listed particular books that I think could be helpful on specific topics in
Reference Notes at the end of some of the sections.
This textbook (like all finite textbooks) has a number of deficiencies.
One of these is a rather low level of mathematical rigor. Thisis partly en-
demic to the subject; rigorous proofs in quantum field theoryare relatively
rare, and do not appear in the overwhelming majority of research papers.
Even some of the most basic notions lack proof; for example, currently
you can get a million dollars from the Clay Mathematics Institute simply
for proving that nonabelian gauge theory actually exists and has a unique
ground state. Given this general situation, and since this is an introductory
book, the proofs that we do have are only outlined. those proofs that we
do have are only outlined.
Another deficiency of this book is that there is no discussionof the
application of quantum field theory to condensed matter physics, where
it also plays an important role. This connection has been important in
the historical development of the subject, and is especially useful if you
already know a lot of advanced statistical mechanics. I do not want this
to be a prerequisite, however, and so I have chosen to keep thefocus on
applications within elementary particle physics.
Yet another deficiency is thatthere are no references to the original
literature. In this regard, I am following a standard trend: as the foun-
dations of a branch of science retreat into history, textbooks become more
and more synthetic and reductionist. For example, it is now rare to see a
new textbook on quantum mechanics that refers to the original papers by
the famous founders of the subject. For guides to the original literature
on quantum field theory, there are a number of other books withextensive
references that you can consult; these includePeskin & Schroeder,Wein-
berg, andSiegel. (Italicized names refer to works listed in the Bibliography.)
Unless otherwise noted, experimental numbers are taken from the Review
of Particle Properties, available online at http://pdg.lbl.gov. Experimen-
tal numbers quoted in this book have an uncertainty of roughly±1 in the
last significiant digit. The Review should be consulted for the most recent
experimental results, and for more precise statements of their uncertainty.
To conclude, let me say that you are about to embark on a tour ofone of

11
humanity’s greatest intellectual endeavors, and certainly the one that has
produced the most precise and accurate description of the natural world as
we find it. I hope you enjoy the ride.

12
Preface for Instructors
On learning that a new text on quantum field theory has appeared, one is
surely tempted to respond with Isidor Rabi’s famous commentabout the
muon: “Who orderedthat?” After all, many excellent textbooks on quan-
tum field theory are already available. I, for example, wouldnot want to be
without my well-worn copies ofQuantum Field Theoryby Lowell S. Brown
(Cambridge 1994),Aspects of Symmetryby Sidney Coleman (Cambridge
1985),Introduction to Quantum Field Theory by Michael E. Peskin and
Daniel V. Schroeder (Westview 1995),Field Theory: A Modern Primerby
Pierre Ramond (Addison-Wesley 1990),Fieldsby Warren Siegel (arXiv.org
2005),The Quantum Theory of Fields, Volumes I, II, and III, by Steven
Weinberg (Cambridge 1995), andQuantum Field Theory in a Nutshellby
my colleague Tony Zee (Princeton 2003), to name just a few of the more
recent texts. Nevertheless, despite the excellence of these and other books,
I have never followed any of them very closely in my twenty years of on-
and-off teaching of a year-long course in relativistic quantum field theory.
As discussed in the Preface for Students, this book is based on the no-
tion that quantum field theory is most readily learned by starting with the
simplest examples and working through their details in a logical fashion.
To this end, I have tried to set things up at the very beginningto antici-
pate the eventual need for renormalization, and not be cavalier about how
the fields are normalized and the parameters defined. I believe that these
precautions take a lot of the “hocus pocus” (to quote Feynman) out of the
“dippy process” of renormalization. Indeed, with this approach, even the
anharmonic oscillator is in need of renormalization; see problem 14.7.
A field theory with many pedagogical virtues isφ^3 theory in six di-
mensions, where its coupling constant is dimensionless. Perhaps because
six dimensions used to seem too outre (though today’s prospective string
theorists don’t even blink), the only introductory textbook I know of that
treats this model isQuantum Field Theoryby George Sterman (Cambridge
1993), though it is also discussed in some more advanced books, such as
Renormalization by John Collins (Cambridge 1984) andFoundations of
Quantum Chromodynamicsby T. Muta (World Scientific 1998). (There is
also a series of lectures by Ed Witten on quantum field theory for math-
ematicians, available online, that treatφ^3 theory.) The reasonφ^3 theory
in six dimensions is a nice example is that its Feynman diagrams have a
simple structure, but still exhibit the generic phenomena of renormalizable
quantum field theory at the one-loop level. (The same cannot be said forφ^4
theory in four dimensions, where momentum-dependent corrections to the
propagator do not appear until the two-loop level.) Thus, inPart I of this
text,φ^3 theory in six dimensions is the primary example. I use it to give

13
introductory treatments of most aspects of relativistic quantum field theory
for spin-zero particles, with a minimum of the technical complications that
arise in more realistic theories (like QED) with higher-spin particles.
Although I eventually discuss the Wilson approach to renormalization
and effective field theory (in section 29), and use effective field theory exten-
sively for the physics of hadrons in Part III, I do not feel it is pedagogically
useful to bring it in at the very beginning, as is sometimes advocated. The
problem is that the key notion of the decoupling of physical processes at dif-
ferent length scales is an unfamiliar one for most students;there is nothing
in typical courses on quantum mechanics or electomagnetismor classical
mechanics to prepare students for this idea (which was deemed worthy of a
Nobel Prize for Ken Wilson in 1982). It also does not provide for a simple
calculational framework, since one must deal with the infinite number of
terms in the effective lagrangian, and then explain why most of them don’t
matter after all. It’s noteworthy that Wilson himself did not spend a lot
of time computing properly normalized perturbativeS-matrix elements, a
skill that we certainly want our students to have; we want them to have
it because a great deal of current research still depends on it. Indeed, the
vaunted success of quantum field theory as a description of the real world is
based almost entirely on our ability to carry out these perturbative calcula-
tions. Studying renormalization early on has other pedagogical advantages.
With the Nobel Prizes to Gerard ’t Hooft and Tini Veltman in 1999 and to
David Gross, David Politzer, and Frank Wilczek in 2004, today’s students
are well aware of beta functions and running couplings, and would like to
understand them. I find that they are generally much more excited about
this (even in the context of toy models) than they are about learning to
reproduce the nearly century-old tree-level calculationsof QED. Andφ^3
theory in six dimensions is asymptotically free, which ultimately provides
for a nice segue to the “real physics” of QCD.
In general I have tried to present topics so that the more interesting as-
pects (from a present-day point of view) come first. An example is anoma-
lies; the traditional approach is to start with theπ^0 →γγ decay rate,
but such a low-energy process seems like a dusty relic to mostof today’s
students. I therefore begin by demonstrating that anomalies destroy the
self-consistency of the great majority of chiral gauge theories, a fact that
strikes me (and, in my experience, most students) as much more interest-
ing and dramatic than an incorrect calculation of theπ^0 decay rate. Then,
when we do eventually get to this process (in section 90), it appears as a
straightforward consequence of what we already learned about anomalies
in sections 75–77.
Nevertheless, I want this book to be useful to those who disagree with
my pedagogical choices, and so I have tried to structure it toallow for

14
maximum flexibility. Each section treats a particular idea or concept or
calculation, and is as self-contained as possible. Each section also lists
its immediate prerequisites, so that it is easy to see how to rearrange the
material to suit your personal preferences.
In some cases, alternative approaches are developed in the problems.
For example, I have chosen to introduce path integrals relatively early
(though not before canonical quantization and operator methods are ap-
plied to free-field theory), and use them to derive Dyson’s expansion. For
those who would prefer to delay the introduction of path integrals (but since
you will have to cover them eventually, why not get it over with?), problem
9.5 outlines the operator-based derivation in the interaction picture.
Another point worth noting is that a textbook and lectures are ideally
complementary. Many sections of this book contain rather tedious mathe-
matical detail that I would not and do not write on the blackboard during
a lecture. (Indeed, the earliest origins of this book are supplementary notes
that I typed up and handed out.) For example, much of the development of
Weyl spinors in sections 34–37 can be left to outside reading. I do encour-
age you not to eliminate this material entirely, however; pedagogically, the
problem with skipping directly to four-component notationis explaining
that (in four dimensions) the hermitian conjugate of a left-handed field is
right handed, a deeply important fact that is the key to solving problems
such as 36.5 and 83.1, which are in turn vital to understanding the struc-
ture of the Standard Model and its extensions. A related topic is computing
scattering amplitudes for Majorana fields; this is essential for modern re-
search on massive neutrinos and supersymmetric particles,though it could
be left out of a time-limited course.
While I have sometimes included more mathematical detail than is ideal
for a lecture, I have also tended to omit explanations based on “physical
intuition.” For example, in section 90, we compute theπ−→ℓ−ν ̄ℓdecay
amplitude (whereℓis a charged lepton) and find that it is proportional to
the lepton mass. There is a well-known heuristic explanation of this fact
that goes something like this: “The pion has spin zero, and sothe lepton
and the antineutrino must emerge with opposite spin, and therefore the
same helicity. An antineutrino is always right-handed, andso the lepton
must be as well. But only the left-handed lepton couples to theW−, so
the decay amplitude vanishes if the left- and right-handed leptons are not
coupled by a mass term.”
This is essentially correct, but the reasoning is a bit more subtle than
it first appears. A student may ask, “Why can’t there be orbital angular
momentum? Then the lepton and the antineutrino could have the same
spin.” The answer is that orbital angular momentum must be perpendicular
to the linear momentum, whereas helicity is (by definition) parallel to the

15
linear momentum; so adding orbital angular momentum cannotchange the
helicity assignments. (This is explored in a simplified model in problem
48.4.) The larger point is that intuitive explanations can almost always be
probed more deeply. This is fine in a classroom, where you are available to
answer questions, but a textbook author has a hard time knowing where
to stop. Too little detail renders the explanations opaque,and too much
can be overwhelming; furthermore the happy medium tends to differ from
student to student. The calculation, on the other hand, is definitive (at
least within the framework being explored, and modulo the possibility of
mathematical error). As Roger Penrose once said, “The greatthing about
physical intuition is that it can be adjusted to fit the facts.” So, in this
book, I have tended to emphasize calculational detail at theexpense of
heuristic reasoning. Lectures should ideally invert this to some extent.
I should also mention that a section of the book is not intended to
coincide exactly with a lecture. The material in some sections could easily
be covered in less than an hour, and some would clearly take more. My
approach in lecturing is to try to keep to a pace that allows the students to
follow the analysis, and then try to come to a more-or-less natural stopping
point when class time is up. This sometimes means ending in the middle
of a long calculation, but I feel that this is better than trying to artificially
speed things along to reach a predetermined destination.
It would take at least three semesters of lectures to cover this entire
book, and so a year-long course must omit some. A sequence I might
follow is 1–23, 26–28, 33–43, 45–48, 51, 52, 54–59, 62–64, 66–68, 24, 69, 70,
44, 53, 71–73, 75–77, 30, 32, 84, 87–89, 29, 82, 83, 90, and, ifany time was
left, a selection of whatever seemed of most interest to me and the students
of the remaining material.
To conclude, I hope you find this book to be a useful tool in working to-
wards our mutual goal of bringing humanity’s understandingof the physics
of elementary particles to a new audience.

16
Acknowledgments
Every book is a collaborative effort, even if there is only oneauthor on
the title page. Any skills I may have as a teacher were first gleaned as a
student in the classes of those who taught me. My first and mostimportant
teachers were my parents, Casimir and Helen Srednicki, to whom this book
is dedicated. In our small town in Ohio, my excellent public-school teachers
included Esta Kefauver, Marie Casher, Carol Baird, Jim Chase, Joe Gerin,
Hugh Laughlin, and Tom Murphy. In college at Cornell, Don Hartill, Bruce
Kusse, Bob Siemann, John Kogut, and Saul Teukolsky taught particularly
memorable courses. In graduate school at Stanford, RobertoPeccei gave
me my first exposure to quantum field theory, in a superb coursethat
required bicycling in by 8:30 AM (which seemed like a major sacrifice at
the time). Everyone in that class very much hoped that Roberto would one
day turn his extensive hand-written lecture notes (which heput on reserve
in the library) into a book. He never did, but I’d like to thinkthat perhaps
a bit of his consummate skill has found its way into this text. I have also
used a couple of his jokes.
My thesis advisor at Stanford, Lenny Susskind, taught me howto think
about physics without getting bogged down in the details. This book in-
cludes a lot of detail that Lenny would no doubt have left out,but while
writing it I have tried to keep his exemplary clarity of thought in mind as
something to strive for.
During my time in graduate school, and subsequently in postdoctoral
positions at Princeton and CERN, and finally as a faculty member at UC
Santa Barbara, I was extremely fortunate to be able to interact with many
excellent physicists, from whom I learned an enormous amount. These
include Stuart Freedman, Eduardo Fradkin, Steve Shenker, Sidney Cole-
man, Savas Dimopoulos, Stuart Raby, Michael Dine, Willy Fischler, Curt
Callan, David Gross, Malcolm Perry, Sam Trieman, Arthur Wightman, Ed
Witten, Hans-Peter Nilles, Daniel Wyler, Dmitri Nanopoulos, John Ellis,
Keith Olive, Jose Fulco, Ray Sawyer, John Cardy, Frank Wilczek, Jim
Hartle, Gary Horowitz, Andy Strominger, and Tony Zee. I am especially
grateful to my Santa Barbara colleagues David Berenstein, Steve Giddings,
Don Marolf, Joe Polchinski, and Bob Sugar, who used various drafts of this
book while teaching quantum field theory, and made various suggestions
for improvement.
I am also grateful to physicists at other institutions who read parts of the
manuscript and also made suggestions, including Oliver de Wolfe, Marcelo
Gleiser, Steve Gottlieb, Arkady Tsetlyn, and Arkady Vainshtein. I must
single out for special thanks Professor Heidi Fearn of Cal State Fullerton,
whose careful reading of Parts I and II allowed me to correct many unclear

17
passages and outright errors that would otherwise have slipped by.
Students over the years have suffered through my varied attempts to
arrive at a pedagogically acceptable scheme for teaching quantum field
theory. I thank all of them for their indulgence. I am especially grateful
to Sam Pinansky, Tae Min Hong, and Sho Yaida for their diligence in
finding and reporting errors, and to Brian Wignal for help with formatting
the manuscript. Also, a number of students from around the world (as
well as Santa Barbara) kindly reported errors in versions ofthis book that
were posted online; these include Omri Bahat-Treidel, Hee-Joong Chung,
Yevgeny Kats, Sue Ann Koay, Peter Lee, Nikhil Jayant Joshi, Kevin Weil,
Dusan Simic, and Miles Stoudenmire. I thank them for their help, and
apologize to anyone that I may have missed.
Throughout this project, the assistance and support of my wife Elo ̈ıse
and daughter Julia were invaluable. Elo ̈ıse read through the manuscript
and made suggestions that often clarified the language. Julia offered advice
on the cover design (a highly stylized Feynman diagram). Andthey both
kindly indulged the amount of time I spent working on this book that you
now hold in your hands.

Part I
Spin Zero

1: Attempts at relativistic quantum mechanics 19

1 Attempts at relativistic quantum mechanics
Prerequisite: none
In order to combine quantum mechanics and relativity, we must first un-
derstand what we mean by “quantum mechanics” and “relativity”. Let us
begin with quantum mechanics.
Somewhere in most textbooks on the subject, one can find a listof the
“axioms of quantum mechanics”. These include statements along the lines
of

The state of the system is represented by a vector in Hilbert
space.
Observables are represented by hermitian operators.
The measurement of an observable yields one of its eigenvalues
as the result.
And so on. We do not need to review these closely here. The axiom we
need to focus on is the one that says that the time evolution ofthe state of
the system is governed by the Schr ̈odinger equation,

i ̄h
∂
∂t
|ψ,t〉=H|ψ,t〉, (1.1)
whereHis the hamiltonian operator, representing the total energy.
Let us consider a very simple system: a spinless, nonrelativistic particle
with no forces acting on it. In this case, the hamiltonian is

H=
1
2 m
P^2 , (1.2)
wheremis the particle’s mass, andPis the momentum operator. In the
position basis, eq. (1.1) becomes

i ̄h
∂
∂t
ψ(x,t) =−
̄h^2
2 m
∇^2 ψ(x,t), (1.3)
whereψ(x,t) =〈x|ψ,t〉is the position-space wave function. We would like
to generalize this to relativistic motion.
The obvious way to proceed is to take

H= +
√
P^2 c^2 +m^2 c^4 , (1.4)
1: Attempts at relativistic quantum mechanics 20

which yields the correct relativistic energy-momentum relation. If we for-
mally expand this hamiltonian in inverse powers of the speedof lightc, we
get

H=mc^2 +
1
2 m
P^2 +.... (1.5)
This is simply a constant (the rest energy), plus the usual nonrelativistic
hamiltonian, eq. (1.2), plus higher-order corrections. With the hamiltonian
given by eq. (1.4), the Schr ̈odinger equation becomes

i ̄h
∂
∂t
ψ(x,t) = +
√
− ̄h^2 c^2 ∇^2 +m^2 c^4 ψ(x,t). (1.6)
Unfortunately, this equation presents us with a number of difficulties. One
is that it apparently treats space and time on a different footing: the time
derivative appears only on the left, outside the square root, and the space
derivatives appear only on the right, under the square root.This asymme-
try between space and time is not what we would expect of a relativistic
theory. Furthermore, if we expand the square root in powers of∇^2 , we get
an infinite number of spatial derivatives acting onψ(x,t); this implies that
eq. (1.6) is not local in space.
We can alleviate these problems by squaring the differentialoperators
on each side of eq. (1.6) before applying them to the wave function. Then
we get

− ̄h^2
∂^2
∂t^2
ψ(x,t) =
(
− ̄h^2 c^2 ∇^2 +m^2 c^4
)
ψ(x,t). (1.7)
This is theKlein-Gordon equation, and it looks a lot nicer than eq. (1.6).
It is second-order in both space and time derivatives, and they appear in a
symmetric fashion.
To better understand the Klein-Gordon equation, let us consider in
more detail what we mean by “relativity”. Special relativity tells us that
physicslooks the samein allinertial frames. To explain what this means, we
first suppose that a certain spacetime coordinate system (ct,x) represents
(by fiat) an inertial frame. Let us definex^0 =ct, and writexμ, where
μ= 0, 1 , 2 ,3, in place of (ct,x). It is also convenient (for reasons not at all
obvious at this point) to definex 0 =−x^0 andxi=xi, wherei= 1, 2 ,3.
This can be expressed more elegantly if we first introduce theMinkowski
metric,

gμν=



− 1
+1
+1
+1


, (1.8)
where blank entries are zero. We then havexμ=gμνxν, where a repeated
index is summed.

1: Attempts at relativistic quantum mechanics 21

To invert this formula, we introduce the inverse ofg, which is confusingly
also calledg, except with both indices up:

gμν=



− 1
+1
+1
+1


. (1.9)
We then havegμνgνρ=δμρ, whereδμρis the Kronecker delta (equal to one
if its two indices take on the same value, zero otherwise). Now we can also
writexμ=gμνxν.
It is a general rule that any pair of repeated (and therefore summed)
indices must consist of one superscript and one subscript; these indices are
said to becontracted. Also, any unrepeated (and therefore unsummed)
indices must match (in both name and height) on the left- and right-hand
sides of any valid equation.
Now we are ready to specify what we mean by an inertial frame. If the
coordinatesxμrepresent an inertial frame (which they do, by assumption),
then so do any other coordinates ̄xμthat are related by

̄xμ= Λμνxν+aμ, (1.10)
where Λμνis aLorentz transformation matrixandaμis atranslation vector.
Both Λμνandaμare constant (that is, independent ofxμ). Furthermore,
Λμνmust obey
gμνΛμρΛνσ=gρσ. (1.11)

Eq. (1.11) ensures that theintervalbetween two different spacetime points
that are labeled byxμandx′μin one inertial frame, and by ̄xμand ̄x′μin
another, is the same. This interval is defined to be

(x−x′)^2 ≡gμν(x−x′)μ(x−x′)ν
= (x−x′)^2 −c^2 (t−t′)^2. (1.12)
In the other frame, we have

( ̄x− ̄x′)^2 =gμν( ̄x−x ̄′)μ( ̄x−x ̄′)ν
=gμνΛμρΛνσ(x−x′)ρ(x−x′)σ
=gρσ(x−x′)ρ(x−x′)σ
= (x−x′)^2 , (1.13)
as desired.
When we say thatphysics looks the same, we mean that two observers
(Alice and Bob, say) using two different sets of coordinates (representing

1: Attempts at relativistic quantum mechanics 22

two different inertial frames) should agree on the predictedresults of all
possible experiments. In the case of quantum mechanics, this requires Alice
and Bob to agree on the value of the wave function at a particular spacetime
point, a point that is called xby Alice and ̄xby Bob. Thus if Alice’s
predicted wave function isψ(x), and Bob’s isψ ̄( ̄x), then we should have
ψ(x) =ψ ̄( ̄x). Furthermore, in order to maintainψ(x) =ψ ̄( ̄x) throughout
spacetime,ψ(x) andψ ̄( ̄x) should obey identical equations of motion. Thus
a candidate wave equation should take the same form in any inertial frame.
Let us see if this is true of the Klein-Gordon equation. We first introduce
some useful notation for spacetime derivatives:

∂μ≡
∂
∂xμ
=
(
+
1
c
∂
∂t
,∇
)
, (1.14)
∂μ≡
∂
∂xμ
=
(
−
1
c
∂
∂t
,∇
)
. (1.15)

Note that
∂μxν=gμν, (1.16)

so that our matching-index-height rule is satisfied.
If ̄xandxare related by eq. (1.10), then∂ ̄and∂are related by

∂ ̄μ= Λμν∂ν. (1.17)
To check this, we note that

∂ ̄ρx ̄σ= (Λρμ∂μ)(Λσνxν+aμ) = ΛρμΛσν(∂μxν) = ΛρμΛσνgμν=gρσ,
(1.18)
as expected. The last equality in eq. (1.18) is another form of eq. (1.11); see
section 2.
We can now write eq. (1.7) as

− ̄h^2 c^2 ∂ 02 ψ(x) = (− ̄h^2 c^2 ∇^2 +m^2 c^4 )ψ(x). (1.19)
After rearranging and identifying∂^2 ≡∂μ∂μ=−∂ 02 +∇^2 , we have

(−∂^2 +m^2 c^2 / ̄h^2 )ψ(x) = 0. (1.20)
This is Alice’s form of the equation. Bob would write

(−∂ ̄^2 +m^2 c^2 / ̄h^2 )ψ ̄( ̄x) = 0. (1.21)
Is Bob’s equation equivalent to Alice’s equation? To see that it is, we set
ψ ̄( ̄x) =ψ(x), and note that

∂ ̄^2 =gμν∂ ̄μ∂ ̄ν=gμνΛμρΛμσ∂ρ∂σ=∂^2. (1.22)
1: Attempts at relativistic quantum mechanics 23

Thus, eq. (1.21) is indeed equivalent to eq. (1.20). The Klein-Gordon equa-
tion is therefore manifestly consistent with relativity: it takes the same
form in every inertial frame.
This is the good news. The bad news is that the Klein-Gordon equation
violates one of the axioms of quantum mechanics: eq. (1.1), the Schr ̈odinger
equation in its abstract form. The abstract Schr ̈odinger equation has the
fundamental property of being first order in the time derivative, whereas the
Klein-Gordon equation is second order. This may not seem tooimportant,
but in fact it has drastic consequences. One of these is that the norm of a
state,

〈ψ,t|ψ,t〉=
∫
d^3 x〈ψ,t|x〉〈x|ψ,t〉=
∫
d^3 xψ∗(x)ψ(x), (1.23)
is not in general time independent. Thus probability is not conserved. The
Klein-Gordon equation obeys relativity, but not quantum mechanics.
Dirac attempted to solve this problem (for spin-one-half particles) by
introducing an extra discrete label on the wave function, toaccount for
spin:ψa(x),a= 1,2. He then tried a Schr ̈odinger equation of the form

i ̄h
∂
∂t
ψa(x) =
(
−i ̄hc(αj)ab∂j+mc^2 (β)ab
)
ψb(x), (1.24)
where all repeated indices are summed, andαjandβare matrices in spin-
space. This equation, theDirac equation, is consistent with the abstract
Schr ̈odinger equation. The state|ψ,a,t〉carries a spin label a, and the
hamiltonian is
Hab=cPj(αj)ab+mc^2 (β)ab, (1.25)

wherePjis a component of the momentum operator.
Since the Dirac equation is linear in both time and space derivatives,
it has a chance to be consistent with relativity. Note that squaring the
hamiltonian yields

(H^2 )ab=c^2 PjPk(αjαk)ab+mc^3 Pj(αjβ+βαj)ab+ (mc^2 )^2 (β^2 )ab. (1.26)
SincePjPk is symmetric on exchange ofjandk, we can replaceαjαkby
its symmetric part,^12 {αj,αk}, where{A,B}=AB+BAis the anticom-
mutator. Then, if we choose matrices such that

{αj,αk}ab= 2δjkδab, {αj,β}ab= 0, (β^2 )ab=δab, (1.27)
we will get
(H^2 )ab= (P^2 c^2 +m^2 c^4 )δab. (1.28)

Thus, the eigenstates ofH^2 are momentum eigenstates, withH^2 eigenvalue
p^2 c^2 +m^2 c^4. This is, of course, the correct relativistic energy-momentum

1: Attempts at relativistic quantum mechanics 24

relation. While it is outside the scope of this section to demonstrate it, it
turns out that the Dirac equation is fully consistent with relativity provided
the Dirac matrices obey eq. (1.27). So we have apparently succeeded in
constructing a quantum mechanical, relativistic theory!
There are, however, some problems. We would like the Dirac matrices
to be 2×2, in order to account for electron spin. However, they must
in fact be larger. To see this, note that the 2×2 Pauli matrices obey
{σi,σj}= 2δij, and are thus candidates for the Diracαimatrices. However,
there is no fourth matrix that anticommutes with these three(easily proven
by writing down the most general 2×2 matrix and working out the three
anticommutators explicitly). Also, we can show that the Dirac matrices
must be even dimensional; see problem 1.1. Thus their minimum size is
4 ×4, and it remains for us to interpret the two extra possible “spin” states.
However, these extra states cause a more severe problem thana mere
overcounting. Acting on a momentum eigenstate,Hbecomes the matrix
cα·p+mc^2 β. In problem 1.1, we find that the trace of this matrix is zero.
Thus the four eigenvalues must be +E(p), +E(p),−E(p),−E(p), where
E(p) = +(p^2 c^2 +m^2 c^4 )^1 /^2. The negative eigenvalues are the problem:
they indicate that there is no ground state. In a more elaborate theory
that included interactions with photons, there seems to be no reason why
a positive energy electron could not emit a photon and drop down into
a negative energy state. This downward cascade could continue forever.
(The same problem also arises in attempts to interpret the Klein-Gordon
equation as a modified form of quantum mechanics.)
Dirac made a wildly brilliant attempt to fix this problem of negative
energy states. His solution is based on an empirical fact about electrons:
they obey the Pauli exclusion principle. It is impossible toput more than
one of them in the same quantum state. What if, Dirac speculated, all
the negative energy states werealready occupied? In this case, a positive
energy electron could not drop into one of these states, by Pauli exclusion.
Many questions immediately arise. Why don’t we see the negative elec-
tric charge of thisDirac sea of electrons? Dirac’s answer: because we’re
used to it. (More precisely, the physical effects of a uniformcharge density
depend on the boundary conditions at infinity that we impose on Maxwell’s
equations, and there is a choice that renders such a uniform charge density
invisible.) However, Dirac noted, if one of these negative energy electrons
were excited into a positive energy state (by, say, a sufficiently energetic
photon), it would leave behind aholein the sea of negative energy elec-
trons. This hole would appear to have positive charge, and positive energy.
Dirac therefore predicted (in 1927) the existence of thepositron, a particle
with the same mass as the electron, but opposite charge. The positron was
found experimentally five years later.

1: Attempts at relativistic quantum mechanics 25

However, we have now jumped from an attempt at a quantum descrip-
tion of asinglerelativistic particle to a theory that apparently requires
aninfinitenumber of particles. Even if we accept this, we still have not
solved the problem of how to describe particles like photonsor pions or
alpha nuclei that donotobey Pauli exclusion.
At this point, it is worthwhile to stop and reflect on why it hasproven
to be so hard to find an acceptable relativistic wave equationfor a sin-
gle quantum particle. Perhaps there is something wrong withour basic
approach.
And there is. Recall the axiom of quantum mechanics that saysthat
“Observables are represented by hermitian operators.” This is not entirely
true. There is one observable in quantum mechanics that isnotrepresented
by a hermitian operator: time. Time enters into quantum mechanics only
when we announce that the “state of the system” depends on an extra
parametert. This parameter is not the eigenvalue of any operator. This is
in sharp contrast to the particle’s positionx, whichisthe eigenvalue of an
operator. Thus, space and time are treated very differently,a fact that is
obscured by writing the Schr ̈odinger equation in terms of the position-space
wave functionψ(x,t). Since space and time are treated asymmetrically, it
is not surprising that we are having trouble incorporating asymmetry that
mixes them up.
So, what are we to do?
In principle, the problem could be an intractable one: it might beim-
possibleto combine quantum mechanics and relativity. In this case, there
would have to be some meta-theory, one that reduces in the nonrelativistic
limit to quantum mechanics, and in the classical limit to relativistic particle
dynamics, but is actually neither.
This, however, turns out not to be the case. We can solve our problem,
but we must put space and time on an equal footing at the outset. There
are two ways to do this. One is to demote position from its status as an
operator, and render it as an extra label, like time. The other is to promote
time to an operator.
Let us discuss the second option first. If time becomes an operator, what
do we use as the time parameter in the Schr ̈odinger equation?Happily, in
relativistic theories, there is more than one notion of time. We can use the
proper timeτ of the particle (the time measured by a clock that moves
with it) as the time parameter. The coordinate timeT(the time measured
by a stationary clock in an inertial frame) is then promoted to an operator.
In the Heisenberg picture (where the state of the system is fixed, but the
operators are functions of time that obey the classical equations of motion),
we would have operatorsXμ(τ), whereX^0 =T. Relativistic quantum
mechanics can indeed be developed along these lines, but it is surprisingly

1: Attempts at relativistic quantum mechanics 26

complicated to do so. (The many times are the problem; any monotonic
function ofτis just as good a candidate asτitself for the proper time, and
this infinite redundancy of descriptions must be understoodand accounted
for.)
One of the advantages of considering different formalisms isthat they
may suggest different directions for generalizations. For example, once
we haveXμ(τ), why not consider adding some more parameters? Then
we would have, for example,Xμ(σ,τ). Classically, this would give us a
continuous family of worldlines, what we might call aworldsheet, and so
Xμ(σ,τ) would describe a propagatingstring. This is indeed the starting
point for string theory.
Thus, promoting time to an operator is a viable option, but iscompli-
cated in practice. Let us then turn to the other option, demoting position
to a label. The first question is, label on what? The answer is,on oper-
ators. Thus, consider assigning an operator to each pointxin space; call
these operatorsφ(x). A set of operators like this is called aquantum field.
In the Heisenberg picture, the operators are also time dependent:

φ(x,t) =eiHt/ ̄hφ(x,0)e−iHt/ ̄h. (1.29)
Thus, both position and (in the Heisenberg picture) time arenow labels on
operators; neither is itself the eigenvalue of an operator.
So, now we have two different approaches to relativistic quantum theory,
approaches that might, in principle, yield different results. This, however,
is not the case: it turns out that any relativistic quantum physics that can
be treated in one formalism can also be treated in the other. Which we
use is a matter of convenience and taste. And,quantum field theory, the
formalism in which position and time are both labels on operators, is much
more convenient and efficient for most problems.
There is another useful equivalence: ordinary nonrelativistic quantum
mechanics, for a fixed number of particles, can be rewritten as a quantum
field theory. This is an informative exercise, since the corresponding physics
is already familiar. Let us carry it out.
Begin with the position-basis Schr ̈odinger equation fornparticles, all
with the same massm, moving in an external potentialU(x), and inter-
acting with each other via an interparticle potentialV(x 1 −x 2 ):

i ̄h
∂
∂t
ψ=
[ n
∑
j=1
(
−
̄h^2
2 m
∇^2 j+U(xj)
)
+
∑n
j=1
j∑− 1
k=1
V(xj−xk)
]
ψ , (1.30)
whereψ=ψ(x 1 ,...,xn;t) is the position-space wave function. The quan-
tum mechanics of this system can be rewritten in the abstractform of

1: Attempts at relativistic quantum mechanics 27

eq. (1.1) by first introducing (in, for now, the Schr ̈odingerpicture) a quan-
tum fielda(x) and its hermitian conjugatea†(x). We take these operators
to have the commutation relations

[a(x),a(x′)] = 0,
[a†(x),a†(x′)] = 0,
[a(x),a†(x′)] =δ^3 (x−x′), (1.31)
whereδ^3 (x) is the three-dimensional Dirac delta function. Thus,a†(x) and
a(x) behave like harmonic-oscillator creation and annihilation operators
that are labeled by a continuous index. In terms of them, we introduce the
hamiltonian operator of our quantum field theory,

H=
∫
d^3 x a†(x)
(
− ̄h
2
2 m∇
(^2) +U(x)
)
a(x)
+^12
∫
d^3 xd^3 y V(x−y)a†(x)a†(y)a(y)a(x). (1.32)
Now consider a time-dependent state of the form
|ψ,t〉=
∫
d^3 x 1 ...d^3 xnψ(x 1 ,...,xn;t)a†(x 1 )...a†(xn)| 0 〉, (1.33)
whereψ(x 1 ,...,xn;t) is some function of thenparticle positions and time,
and| 0 〉is thevacuum state, the state that is annihilated by all thea’s,
a(x)| 0 〉= 0. (1.34)
It is now straightforward (though tedious) to verify that eq. (1.1), the ab-
stract Schr ̈odinger equation, is obeyed if and only if the functionψsatisfies
eq. (1.30).
Thus we can interpret the state| 0 〉as a state of “no particles”, the state
a†(x 1 )| 0 〉as a state with one particle at positionx 1 , the statea†(x 1 )a†(x 2 )| 0 〉
as a state with one particle at positionx 1 and another at positionx 2 , and
so on. The operator
N=
∫
d^3 x a†(x)a(x) (1.35)
counts the total number of particles. It commutes with the hamiltonian,
as is easily checked; thus, if we start with a state ofnparticles, we remain
with a state ofnparticles at all times.
However, we can imagine generalizations of this version of the theory
(generalizations that would not be possible without the field formalism) in
which the number of particles isnotconserved. For example, we could try
adding toHa term like
∆H∝
∫
d^3 x
[
a†(x)a^2 (x) + h.c.
]

. (1.36)

1: Attempts at relativistic quantum mechanics 28

This term doesnotcommute withN, and so the number of particles would
not be conserved with this addition toH.
Theories in which the number of particles can change as time evolves are
a good thing: they are needed for correct phenomenology. We are already
familiar with the notion that atoms can emit and absorb photons, and so
we had better have a formalism that can incorporate this phenomenon. We
are less familiar with emission and absorption (that is to say, creation and
annihilation) of electrons, but this process also occurs innature; it is less
common because it must be accompanied by the emission or absorption of
a positron, antiparticle to the electron. There are not a lotof positrons
around to facilitate electron annihilation, whilee+e−pair creation requires
us to have on hand at least 2mc^2 of energy available for the rest-mass
energy of these two particles. The photon, on the other hand,is its own
antiparticle, and has zero rest mass; thus photons are easily and copiously
produced and destroyed.
There is another important aspect of the quantum theory specified by
eqs. (1.32) and (1.33). Because the creation operators commute with each
other, only the completely symmetric part ofψ survives the integration
in eq. (1.33). Therefore, without loss of generality, we canrestrict our
attention toψ’s of this type:

ψ(...xi...xj...;t) = +ψ(...xj...xi...;t). (1.37)
This means that we have a theory ofbosons, particles that (like photons or
pions or alpha nuclei) obey Bose-Einstein statistics. If wewant Fermi-Dirac
statistics instead, we must replace eq. (1.31) with

{a(x),a(x′)}= 0,
{a†(x),a†(x′)}= 0,
{a(x),a†(x′)}=δ^3 (x−x′), (1.38)
where again{A,B}=AB+BAis the anticommutator. Now only the fully
antisymmetric part ofψsurvives the integration in eq. (1.33), and so we
can restrict our attention to

ψ(...xi...xj...;t) =−ψ(...xj...xi...;t). (1.39)
Thus we have a theory offermions. It is straightforward to check that
the abstract Schr ̈odinger equation, eq. (1.1), still implies thatψobeys the
differential equation (1.30).^1 Interestingly, there is no simple way to write

(^1) Now, however, the ordering of theaanda†operators in the last term of eq. (1.32)
becomes significant, and must be as written.

1: Attempts at relativistic quantum mechanics 29

down a quantum field theory with particles that obey Boltzmann statistics,
corresponding to a wave function with no particular symmetry. This is a
hint of thespin-statisticstheorem, which applies torelativisticquantum
field theory. It says thatinteractingparticles with integer spin must be
bosons, andinteractingparticles with half-integer spin must be fermions.
In ournonrelativisticexample, the interacting particles clearly have spin
zero (because their creation operators carry no labels thatcould be inter-
preted as corresponding to different spin states), but can beeither bosons
or fermions, as we have seen.
Now that we have seen how to rewrite the nonrelativistic quantum me-
chanics of multiple bosons or fermions as a quantum field theory, it is time
to try to construct a relativistic version.

Reference Notes
The history of the physics of elementary particles is recounted inPais. A
brief overview can be found inWeinberg I. More details on quantum field
theory for nonrelativistic particles can be found inBrown.

Problems
1.1) Show that the Dirac matrices must be even dimensional. Hint: show
that the eigenvalues ofβare all±1, and that Trβ= 0. To show that
Trβ= 0, consider, e.g., Trα^21 β. Similarly, show that Trαi= 0.
1.2) With the hamiltonian of eq. (1.32), show that the state defined in
eq. (1.33) obeys the abstract Schr ̈odinger equation, eq. (1.1), if and
only if the wave function obeys eq. (1.30). Your demonstration should
apply both to the case of bosons, where the particle creationand anni-
hilation operators obey the commutation relations of eq. (1.31), and
to fermions, where the particle creation and annihilation operators
obey the anticommutation relations of eq. (1.38).
1.3) Show explicitly that [N,H] = 0, whereHis given by eq. (1.32) and
Nby eq. (1.35).
2 Lorentz Invariance (prerequisite: 1)
Prerequisite: 1
ALorentz transformation is a linear, homogeneous change of coordinates
fromxμto ̄xμ,
x ̄μ= Λμνxν, (2.1)

that preserves theintervalx^2 betweenxμand the origin, where

x^2 ≡xμxμ=gμνxμxν=x^2 −c^2 t^2. (2.2)
This means that the matrix Λμνmust obey

gμνΛμρΛνσ=gρσ, (2.3)
where

gμν=



− 1
+1
+1
+1


. (2.4)
is the Minkowski metric.
Note that this set of transformations includes ordinary spatial rotations:
take Λ^00 = 1, Λ^0 i= Λi 0 = 0, and Λij =Rij, whereRis an orthogonal
rotation matrix.
The set of all Lorentz transformations forms agroup: the product of
any two Lorentz transformations is another Lorentz transformation; the
product is associative; there is an identity transformation, Λμν =δμν;
and every Lorentz transformation has an inverse. It is easy to demonstrate
these statements explicitly. For example, to find the inverse transformation
(Λ−^1 )μν, note that the left-hand side of eq. (2.3) can be written as ΛνρΛνσ,
and that we can raise theρindex on both sides to get ΛνρΛνσ=δρσ. On
the other hand, by definition, (Λ−^1 )ρνΛνσ=δρσ. Therefore

(Λ−^1 )ρν= Λνρ. (2.5)
Another useful version of eq. (2.3) is

gμνΛρμΛσν=gρσ. (2.6)
To get eq. (2.6), start with eq. (2.3), but with the inverse transformations
(Λ−^1 )μρand (Λ−^1 )νσ. Then use eq. (2.5), raise all down indices, and lower
all up indices. The result is eq. (2.6).
For an infinitesimal Lorentz transformation, we can write

Λμν=δμν+δωμν. (2.7)
2: Lorentz Invariance 31

Eq. (2.3) can be used to show thatδωwith both indices down (or up) is
antisymmetric:
δωρσ=−δωσρ. (2.8)

Thus there are six independent infinitesimal Lorentz transformations (in
four spacetime dimensions). These can be divided into three rotations
(δωij=−εijkˆnkδθfor a rotation by angleδθabout the unit vectorˆn) and
three boosts (δωi 0 = ˆniδηfor a boost in the directionˆnbyrapidityδη).
Not all Lorentz transformations can be reached by compounding in-
finitesimal ones. If we take the determinant of eq. (2.5), we get (det Λ)−^1 =
det Λ, which implies det Λ =±1. Transformations with det Λ = +1 are
proper, and transformations with det Λ =−1 areimproper. Note that the
product of any two proper Lorentz transformations is proper, and that
infinitesimal transformations of the form Λ = 1 +δωare proper. There-
fore, any transformation that can be reached by compoundinginfinitesimal
ones is proper. The proper transformations form asubgroupof the Lorentz
group.
Another subgroup is that of theorthochronousLorentz transformations:
those for which Λ^00 ≥+1. Note that eq. (2.3) implies (Λ^00 )^2 −Λi 0 Λi 0 = 1;
thus, either Λ^00 ≥+1 or Λ^00 ≤ −1. An infinitesimal transformation is
clearly orthochronous, and it is straightforward to show that the product
of two orthochronous transformations is also orthochronous.
Thus, the Lorentz transformations that can be reached by compounding
infinitesimal ones are both proper and orthochronous, and they form a
subgroup. We can introduce two discrete transformations that take us out
of this subgroup:parityandtime reversal. The parity transformation is

Pμν= (P−^1 )μν=



+1
− 1
− 1
− 1


. (2.9)
It is orthochronous, but improper. The time-reversal transformation is

Tμν= (T−^1 )μν=



− 1
+1
+1
+1


. (2.10)
It is nonorthochronous and improper.
Generally, when a theory is said to beLorentz invariant, this means
under the proper orthochronous subgroup only. Parity and time reversal
are treated separately. It is possible for a quantum field theory to be
invariant under the proper orthochronous subgroup, but notunder parity
and/or time-reversal.

2: Lorentz Invariance 32

From here on, in this section, we will treat the proper orthochronous
subgroup only. Parity and time reversal will be treated in section 23.
In quantum theory, symmetries are represented by unitary (or antiu-
nitary) operators. This means that we associate a unitary operatorU(Λ)
to each proper, orthochronous Lorentz transformation Λ. These operators
must obey the composition rule

U(Λ′Λ) =U(Λ′)U(Λ). (2.11)
For an infinitesimal transformation, we can write

U(1+δω) =I+2 ̄ihδωμνMμν, (2.12)
whereMμν=−Mνμis a set of hermitian operators called thegenerators
of the Lorentz group. If we start withU(Λ)−^1 U(Λ′)U(Λ) =U(Λ−^1 Λ′Λ), let
Λ′= 1 +δω′, and expand both sides to linear order inδω, we get

δωμνU(Λ)−^1 MμνU(Λ) =δωμνΛμρΛνσMρσ. (2.13)
Then, sinceδωμν is arbitrary (except for being antisymmetric), the anti-
symmetric part of its coefficient on each side must be the same. In this
case, becauseMμνis already antisymmetric (by definition), we have

U(Λ)−^1 MμνU(Λ) = ΛμρΛνσMρσ. (2.14)
We see that each vector index onMμν undergoes its own Lorentz trans-
formation. This is a general result: any operator carrying one or more
vector indices should behave similarly. For example, consider the energy-
momentum four-vectorPμ, whereP^0 is the hamiltonianHandPiare the
components of the total three-momentum operator. We expect

U(Λ)−^1 PμU(Λ) = ΛμνPν. (2.15)
If we now let Λ = 1 +δωin eq. (2.14), expand to linear order inδω,
and equate the antisymmetric part of the coefficients ofδωμν, we get the
commutation relations

[Mμν,Mρσ] =i ̄h
(
gμρMνσ−(μ↔ν)
)
−(ρ↔σ). (2.16)
These commutation relations specify theLie algebraof the Lorentz group.
We can identify the components of the angular momentum operatorJas
Ji≡^12 εijkMjk, and the components of the boost operatorKasKi≡Mi^0.
We then find from eq. (2.16) that

[Ji,Jj] =i ̄hεijkJk,
[Ji,Kj] =i ̄hεijkKk,
[Ki,Kj] =−i ̄hεijkJk. (2.17)
2: Lorentz Invariance 33

The first of these is the usual set of commutators for angular momentum,
and the second says thatKtransforms as a three-vector under rotations.
The third implies that a series of boosts can be equivalent toa rotation.
Similarly, we can let Λ = 1 +δωin eq. (2.15) to get

[Pμ,Mρσ] =i ̄h
(
gμσPρ−(ρ↔σ)
)
, (2.18)
which becomes

[Ji,H] = 0,
[Ji,Pj] =i ̄hεijkPk,
[Ki,H] =i ̄hPi,
[Ki,Pj] =i ̄hδijH , (2.19)
Also, the components ofPμshould commute with each other:

[Pi,Pj] = 0,
[Pi,H] = 0. (2.20)
Together, eqs. (2.17), (2.19), and (2.20) form the Lie algebra of thePoincar ́e
group.
Let us now consider what should happen to a quantum scalar fieldφ(x)
under a Lorentz transformation. We begin by recalling how time evolution
works in the Heisenberg picture:

e+iHt/ ̄hφ(x,0)e−iHt/ ̄h=φ(x,t). (2.21)
Obviously, this should have a relativistic generalization,

e−iPx/ ̄hφ(0)e+iPx/ ̄h=φ(x), (2.22)
wherePx=Pμxμ =P·x−Hct. We can make this a little fancier by
defining the unitaryspacetime translation operator

T(a)≡exp(−iPμaμ/ ̄h). (2.23)
Then we have
T(a)−^1 φ(x)T(a) =φ(x−a). (2.24)

For an infinitesimal translation,

T(δa) =I− ̄hiδaμPμ. (2.25)
Comparing eqs. (2.12) and (2.25), we see that eq. (2.24) leads us to expect

U(Λ)−^1 φ(x)U(Λ) =φ(Λ−^1 x). (2.26)
2: Lorentz Invariance 34

Derivatives ofφthen carry vector indices that transform in the appropriate
way, e.g.,
U(Λ)−^1 ∂μφ(x)U(Λ) = Λμρ∂ ̄ρφ(Λ−^1 x), (2.27)

where the bar on a derivative means that it is with respect to the argument
x ̄= Λ−^1 x. Eq. (2.27) also implies

U(Λ)−^1 ∂^2 φ(x)U(Λ) =∂ ̄^2 φ(Λ−^1 x), (2.28)
so that the Klein-Gordon equation, (−∂^2 +m^2 / ̄h^2 c^2 )φ = 0, is Lorentz
invariant, as we saw in section 1.

Reference Notes
A detailed discussion of quantum Lorentz transformations can be found in
Weinberg I.

Problems
2.1) Verify that eq. (2.8) follows from eq. (2.3).
2.2) Verify that eq. (2.14) follows fromU(Λ)−^1 U(Λ′)U(Λ) =U(Λ−^1 Λ′Λ).
2.3) Verify that eq. (2.16) follows from eq. (2.14).
2.4) Verify that eq. (2.17) follows from eq. (2.16).
2.5) Verify that eq. (2.18) follows from eq. (2.15).
2.6) Verify that eq. (2.19) follows from eq. (2.18).
2.7) What property should be attributed to the translation operatorT(a)
that could be used to prove eq. (2.20)?
2.8) a) Let Λ = 1 +δωin eq. (2.26), and show that
[φ(x),Mμν] =Lμνφ(x), (2.29)
where
Lμν≡ ̄hi(xμ∂ν−xν∂μ). (2.30)
b) Show that [[φ(x),Mμν],Mρσ] =LμνLρσφ(x).
c) Prove theJacobi identity, [[A,B],C] + [[B,C],A] + [[C,A],B] = 0.
Hint: write out all the commutators.
d) Use your results from parts (b) and (c) to show that
[φ(x),[Mμν,Mρσ]] = (LμνLρσ−LρσLμν)φ(x). (2.31)
2: Lorentz Invariance 35

e) Simplify the right-hand side of eq. (2.31) as much as possible.
f) Use your results from part (e) to verify eq. (2.16), up to the possi-
bility of a term on the right-hand side that commutes withφ(x) and
its derivatives. (Such a term, called acentral charge, in fact does not
arise for the Lorentz algebra.)
2.9) Let us write
Λρτ=δρτ+2 ̄ihδωμν(SμνV )ρτ, (2.32)
where
(SμνV )ρτ≡ ̄hi(gμρδντ−gνρδμτ) (2.33)
are matrices which constitute thevector representationof the Lorentz
generators.
a) Let Λ = 1 +δωin eq. (2.27), and show that
[∂ρφ(x),Mμν] =Lμν∂ρφ(x) + (SμνV )ρτ∂τφ(x). (2.34)
b) Show that the matricesSμνV must have the same commutation
relations as the operatorsMμν. Hint: see the previous problem.
c) For a rotation by an angleθabout thezaxis, we have
Λμν=



1 0 0 0
0 cosθ −sinθ 0
0 sinθ cosθ 0
0 0 0 1


. (2.35)
Show that
Λ = exp(−iθS^12 V/ ̄h). (2.36)
d) For a boost byrapidityηin thezdirection, we have
Λμν=



coshη 0 0 sinhη
0 1 0 0
0 0 1 0
sinhη 0 0 coshη


. (2.37)
Show that
Λ = exp(+iηS^30 V/ ̄h). (2.38)
3: Canonical Quantization of Scalar Fields 36

3 Canonical Quantization of Scalar Fields (2)
Prerequisite: 2
Let us go back and drastically simplify the hamiltonian we constructed in
section 1, reducing it to the hamiltonian for free particles:

H=
∫
d^3 x a†(x)
(
− 21 m∇^2
)
a(x)
=
∫
d^3 p 21 mp^2 ̃a†(p) ̃a(p), (3.1)
where

a ̃(p) =
∫
d^3 x
(2π)^3 /^2
e−ip·xa(x). (3.2)
Here we have simplified our notation by setting

̄h= 1. (3.3)
The appropriate factors of ̄hcan always be restored in any of our formulas
via dimensional analysis. The commutation (or anticommutation) relations
of the ̃a(p) and ̃a†(p) operators are

[ ̃a(p), ̃a(p′)]∓= 0,
[ ̃a†(p), ̃a†(p′)]∓= 0,
[ ̃a(p), ̃a†(p′)]∓=δ^3 (p−p′), (3.4)
where [A,B]∓is either the commutator (if we want a theory of bosons)
or the anticommutator (if we want a theory of fermions). Thus ̃a†(p) can
be interpreted as creating a state of definite momentump, and eq. (3.1)
describes a theory of free particles. The ground state is thevacuum| 0 〉; it
is annihilated by ̃a(p),
̃a(p)| 0 〉= 0, (3.5)

and so its energy eigenvalue is zero. The other eigenstates ofHare all of
the form ̃a†(p 1 )... ̃a†(pn)| 0 〉, and the corresponding energy eigenvalue is
E(p 1 ) +...+E(pn), whereE(p) = 21 mp^2.
It is easy to see how to generalize this theory to a relativistic one; all we
need to do is use the relativistic energy formulaE(p) = +(p^2 c^2 +m^2 c^4 )^1 /^2 :

H=
∫
d^3 p(p^2 c^2 +m^2 c^4 )^1 /^2 ̃a†(p) ̃a(p). (3.6)
Now we have a theory of freerelativisticspin-zero particles, and they can
be either bosons or fermions.

3: Canonical Quantization of Scalar Fields 37

Is this theory really Lorentz invariant? We will answer thisquestion (in
the affirmative) in a very roundabout way: by constructing it again, from
a rather different point of view, a point of view that emphasizes Lorentz
invariance from the beginning.
We will start with theclassicalphysics of areal scalar fieldφ(x).Real
means thatφ(x) assigns a real number to every point in spacetime.Scalar
means that Alice [who uses coordinatesxμand calls the fieldφ(x)] and Bob
[who uses coordinates ̄xμ, related to Alice’s coordinates by ̄xμ= Λμνxν+aν,
and calls the field ̄φ( ̄x)], agree on the numerical value of the field:φ(x) =
φ ̄( ̄x). This then implies that the equation of motion forφ(x) must be the
same as that for ̄φ( ̄x). We have already met an equation of this type: the
Klein-Gordon equation,

(−∂^2 +m^2 )φ(x) = 0. (3.7)
Here we have simplified our notation by setting

c= 1 (3.8)
in addition to ̄h= 1. As with ̄h, factors ofccan restored, if desired, by
dimensional analysis.
We will adopt eq. (3.7) as the equation of motion that we wouldlike
φ(x) to obey. It should be emphasized at this point that we are doing
classical physics of areal scalar field. We arenot to think ofφ(x) as a
quantum wave function. Thus, there should not be any factorsof ̄hin this
version of the Klein-Gordon equation. This means that the parameterm
must have dimensions of inverse length;misnot(yet) to be thought of as
a mass.
The equation of motion can be derived from variation of an action
S=

∫
dtL, whereLis the lagrangian. Since the Klein-Gordon equation is
local, we expect that the lagrangian can be written as the space integral of
alagrangian densityL: L=

∫
d^3 xL. Thus,S=
∫
d^4 xL. The integration
measured^4 xis Lorentz invariant: if we change to coordinates ̄xμ= Λμνxν,
we haved^4 x ̄=|det Λ|d^4 x=d^4 x. Thus, for the action to be Lorentz in-
variant, the lagrangian density must be a Lorentz scalar: L(x) =L ̄( ̄x).
Then we haveS ̄=

∫
d^4 ̄xL ̄( ̄x) =
∫
d^4 xL(x) =S. Any simple function of
φis a Lorentz scalar, and so are products of derivatives with all indices
contracted, such as∂μφ∂μφ. We will take forL

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 + Ω 0 , (3.9)
where Ω 0 is an arbitrary constant. We find the equation motion (also known
as theEuler-Lagrange equation) by making an infinitesimal variationδφ(x)

3: Canonical Quantization of Scalar Fields 38

inφ(x), and requiring the corresponding variation of the action to vanish:

0 =δS
=
∫
d^4 x
[
−^12 ∂μδφ∂μφ−^12 ∂μφ∂μδφ−m^2 φδφ
]
=
∫
d^4 x
[
+∂μ∂μφ−m^2 φ
]
δφ. (3.10)
In the last line, we have integrated by parts in each of the first two terms,
putting both derivatives onφ. We assumeδφ(x) vanishes at infinity in
any direction (spatial or temporal), so that there is no surface term. Since
δφ has an arbitraryxdependence, eq. (3.10) can be true if and only if
(−∂^2 +m^2 )φ= 0.
One solution of the Klein-Gordon equation is a plane wave of the form
exp(ik·x±iωt), wherekis an arbitrary real wave-vector, and

ω= +(k^2 +m^2 )^1 /^2. (3.11)
The general solution (assuming boundary conditions that requireφto re-
main finite at spatial infinity) is then

φ(x,t) =
∫ d (^3) k
f(k)
[
a(k)eik·x−iωt+b(k)eik·x+iωt
]
, (3.12)
wherea(k) andb(k) are arbitrary functions of the wave vectork, andf(k)
is a redundant function of the magnitude ofkwhich we have inserted for
later convenience. Note that,if we were attempting to interpretφ(x) as
a quantum wave function (which we most definitely arenot), then the
second term would constitute the “negative energy” contributions to the
wave function. This is because a plane-wave solution of the nonrelativistic
Schr ̈odinger equation for a single particle looks like exp(ip·x−iE(p)t),
withE(p) = 21 mp^2 ; there is a minus sign in front of the positive energy. We
aretrying to interpret eq. (3.12) as areal classical field, but this formula
does not generically result inφbeing real. We must imposeφ∗(x) =φ(x),
where
φ∗(x,t) =
∫ d (^3) k
f(k)
[
a∗(k)e−ik·x+iωt+b∗(k)e−ik·x−iωt
]

=
∫
d^3 k
f(k)
[
a∗(k)e−ik·x+iωt+b∗(−k)e+ik·x−iωt
]
. (3.13)

In the second term on the second line, we have changed the dummy inte-
gration variable fromkto−k. Comparing eqs. (3.12) and (3.13), we see

3: Canonical Quantization of Scalar Fields 39

thatφ∗(x) =φ(x) requiresb∗(−k) =a(k). Imposing this condition, we
can rewriteφas

φ(x,t) =
∫
d^3 k
f(k)
[
a(k)eik·x−iωt+a∗(−k)eik·x+iωt
]
=
∫ d (^3) k
f(k)
[
a(k)eik·x−iωt+a∗(k)e−ik·x+iωt
]

=
∫ d (^3) k
f(k)
[
a(k)eikx+a∗(k)e−ikx
]
, (3.14)
wherekx=k·x−ωtis the Lorentz-invariant product of the four-vectors
xμ= (t,x) andkμ= (ω,k):kx=kμxμ=gμνkμxν. Note that
k^2 =kμkμ=k^2 −ω^2 =−m^2. (3.15)
A four-momentumkμthat obeysk^2 =−m^2 is said to beon the mass shell,
oron shellfor short.
It is now convenient to choosef(k) so thatd^3 k/f(k) is Lorentz invariant.
An integration measure that is manifestly invariant under orthochronous
Lorentz transformations isd^4 k δ(k^2 +m^2 )θ(k^0 ), whereδ(x) is the Dirac delta
function,θ(x) is the unit step function, andk^0 is treated as an independent
integration variable. We then have
∫+∞
−∞
dk^0 δ(k^2 +m^2 )θ(k^0 ) =

1
2 ω
. (3.16)
Here we have used the rule
∫+∞

−∞
dx δ(g(x)) =
∑
i
1
|g′(xi)|
, (3.17)
whereg(x) is any smooth function ofxwith simple zeros atx=xi; in our
case, the only zero is atk^0 =ω.
Thus we see that if we takef(k)∝ω, thend^3 k/f(k) will be Lorentz
invariant. We will takef(k) = (2π)^32 ω. It is then convenient to give the
corresponding Lorentz-invariant differential its own name:

dk ̃≡ d
(^3) k
(2π)^32 ω

. (3.18)
Thus we finally have

φ(x) =
∫
dk ̃
[
a(k)eikx+a∗(k)e−ikx
]
. (3.19)

3: Canonical Quantization of Scalar Fields 40

We can also invert this formula to geta(k) in terms ofφ(x). We have
∫
d^3 x e−ikxφ(x) = 21 ωa(k) + 21 ωe^2 iωta∗(−k),
∫
d^3 x e−ikx∂ 0 φ(x) =−i 2 a(k) + 2 ie^2 iωta∗(−k). (3.20)
We can combine these to get

a(k) =
∫
d^3 x e−ikx
[
i∂ 0 φ(x) +ωφ(x)
]
=i
∫
d^3 x e−ikx
↔
∂ 0 φ(x), (3.21)
wheref

↔
∂μg≡f(∂μg)−(∂μf)g, and∂ 0 φ=∂φ/∂t= ̇φ. Note thata(k) is
time independent.
Now that we have the lagrangian, we can construct the hamiltonian by
the usual rules. Recall that, given a lagrangianL(qi,q ̇i) as a function of
some coordinatesqiand their time derivatives ̇qi, the conjugate momenta
are given bypi=∂L/∂q ̇i, and the hamiltonian byH=
∑
ipiq ̇i−L. In
our case, the role ofqi(t) is played byφ(x,t), withxplaying the role of a
(continuous) index. The appropriate generalizations are then

Π(x) =
∂L
∂φ ̇(x)
(3.22)
and
H= Π ̇φ−L, (3.23)

where∫ H is thehamiltonian density, and the hamiltonian itself isH =
d^3 xH. In our case, we have

Π(x) = ̇φ(x) (3.24)
and
H=^12 Π^2 +^12 (∇φ)^2 +^12 m^2 φ^2 −Ω 0. (3.25)

Using eq. (3.19), we can writeHin terms of thea(k) anda∗(k) coefficients:

H=−Ω 0 V+^12
∫
dk ̃ ̃dk′d^3 x
[
(
−iω a(k)eikx+iω a∗(k)e−ikx
)(
−iω′a(k′)eik
′x
+iω′a∗(k′)e−ik
′x)
+
(
+ika(k)eikx−ika∗(k)e−ikx
)
·
(
+ik′a(k′)eik
′x
−ik′a∗(k′)e−ik
′x)
+m^2
(
a(k)eikx+a∗(k)e−ikx
)(
a(k′)eik
′x
+a∗(k′)e−ik
′x)]
3: Canonical Quantization of Scalar Fields 41

=−Ω 0 V+^12 (2π)^3
∫
dk ̃dk ̃′
[
δ^3 (k−k′)(+ωω′+k·k′+m^2 )
×
(
a∗(k)a(k′)e−i(ω−ω
′)t
+a(k)a∗(k′)e+i(ω−ω
′)t)
+δ^3 (k+k′)(−ωω′−k·k′+m^2 )
×
(
a(k)a(k′)e−i(ω+ω
′)t
+a∗(k)a∗(k′)e+i(ω+ω
′)t)
=−Ω 0 V+^12
∫
dk ̃^1
2 ω
[
(+ω^2 +k^2 +m^2 )
(
a∗(k)a(k) +a(k)a∗(k)
)
+ (−ω^2 +k^2 +m^2 )
(
a(k)a(−k)e−^2 iωt+a∗(k)a∗(−k)e+2iωt
)]
=−Ω 0 V+^12
∫
dk ω ̃
(
a∗(k)a(k) +a(k)a∗(k)
)
, (3.26)
whereV is the volume of space. To get the second equality, we used
∫
d^3 x eiq·x= (2π)^3 δ^3 (q). (3.27)

To get the third equality, we integrated overk′, usingdk ̃

′
=d^3 k′/(2π)^32 ω′.
The last equality then follows fromω= (k^2 +m^2 )^1 /^2. Also, we were careful
to keep the ordering ofa(k) anda∗(k) unchanged throughout, in anticipa-
tion of passing to the quantum theory where these classical functions will
become operators that may not commute.
Let us take up the quantum theory now. We can go from classical
to quantum mechanics viacanonical quantization. This means that we
promoteqiandpito operators, with commutation relations [qi,qj] = 0,
[pi,pj] = 0, and [qi,pj] =i ̄hδij. In the Heisenberg picture, these operators
should be taken at equal times. In our case, where the “index”is continuous
(and we have set ̄h= 1), we have

[φ(x,t),φ(x′,t)] = 0,
[Π(x,t),Π(x′,t)] = 0,
[φ(x,t),Π(x′,t)] =iδ^3 (x−x′). (3.28)
From thesecanonical commutation relations, and from eqs. (3.21) and (3.24),
we can deduce

[a(k),a(k′)] = 0,
[a†(k),a†(k′)] = 0,
[a(k),a†(k′)] = (2π)^32 ω δ^3 (k−k′). (3.29)
3: Canonical Quantization of Scalar Fields 42

We are now denotinga∗(k) as a†(k), since a†(k) is now the hermitian
conjugate (rather than the complex conjugate) of the operatora(k). We
can now rewrite the hamiltonian as

H=
∫
dk ω a ̃ †(k)a(k) + (E 0 −Ω 0 )V , (3.30)
where
E 0 =^12 (2π)−^3

∫
d^3 k ω (3.31)
is the total zero-point energy of all the oscillators per unit volume, and,
using eq. (3.27), we have interpreted (2π)^3 δ^3 ( 0 ) as the volume of spaceV.
If we integrate in eq. (3.31) over the whole range ofk, the value ofE 0 is
infinite. If we integrate only up to a maximum value of Λ, a number known
as theultraviolet cutoff, we find

E 0 =
Λ^4
16 π^2
, (3.32)
where we have assumed Λ≫m. This is physically justified if, in the real
world, the formalism of quantum field theory breaks down at some large
energy scale. For now, we simply note that the value of Ω 0 is arbitrary, and
so we are free to choose Ω 0 =E 0. With this choice, the ground state has
energy eigenvalue zero. Now, if we like, we can take the limitΛ→∞, with
no further consequences. (We will meet more of theseultraviolet divergences
after we introduce interactions.)
The hamiltonian of eq. (3.30) is now the same as that of eq. (3.6), with
a(k) = [(2π)^32 ω]^1 /^2 ̃a(k). The commutation relations (3.4) and (3.29) are
also equivalent, if we choose commutators (rather than anticommutators)
in eq. (3.4). Thus,we have re-derived the hamiltonian of free relativistic
bosons by quantization of a scalar field whose equation of motion is the
Klein-Gordon equation.The parametermin the lagrangian is now seen to
be the mass of the particle in the quantum theory. (More precisely, since
mhas dimensions of inverse length, the particle mass is ̄hcm.)
What if we want fermions? Then we should use anticommutatorsin
eqs. (3.28) and (3.29). There is a problem, though; eq. (3.26) does not then
become eq. (3.30). Instead, we getH=−Ω 0 V, a simple constant. Clearly
there is something wrong with using anticommutators. This is another hint
of the spin-statistics theorem, which we will take up in section 4.
Next, we would like to add Lorentz-invariant interactions to our theory.
With the formalism we have developed, this is easy to do. Any local func-
tion ofφ(x) is a Lorentz scalar, and so if we add a term likeφ^3 orφ^4 to
the lagrangian densityL, the resulting action will still be Lorentz invariant.
Now, however, we will have interactions among the particles. Our next task
is to deduce the consequences of these interactions.

3: Canonical Quantization of Scalar Fields 43

However, we already have enough tools at our disposal to prove the
spin-statistics theorem for spin-zero particles, and thatis what we turn to
next.

Problems
3.1) Derive eq. (3.29) from eqs. (3.21), (3.24), and (3.28).
3.2) Use the commutation relations, eq. (3.29), to show explicitly that a
state of the form
|k 1 ...kn〉≡a†(k 1 )...a†(kn)| 0 〉 (3.33)
is an eigenstate of the hamiltonian, eq. (3.30), with eigenvalueω 1 +
...+ωn. The vacuum| 0 〉is annihilated bya(k),a(k)| 0 〉= 0, and we
take Ω 0 =E 0 in eq. (3.30).
3.3) UseU(Λ)−^1 φ(x)U(Λ) =φ(Λ−^1 x) to show that
U(Λ)−^1 a(k)U(Λ) =a(Λ−^1 k),
U(Λ)−^1 a†(k)U(Λ) =a†(Λ−^1 k), (3.34)
and hence that
U(Λ)|k 1 ...kn〉=|Λk 1 ...Λkn〉, (3.35)
where|k 1 ...kn〉=a†(k 1 )...a†(kn)| 0 〉is a state ofnparticles with
momentak 1 ,...,kn.
3.4) Recall thatT(a)−^1 φ(x)T(a) =φ(x−a), whereT(a)≡exp(−iPμaμ)
is the spacetime translation operator, and P^0 is identified as the
hamiltonianH.
a) Letaμbe infinitesimal, and derive an expression for [φ(x),Pμ].
b) Show that the time component of your result is equivalent to the
Heisenberg equation of motioniφ ̇= [φ,H].
c) For a free field, use the Heisenberg equation to derive the Klein-
Gordon equation.
d) Define a spatial momentum operator
P≡−
∫
d^3 xΠ(x)∇φ(x). (3.36)
Use the canonical commutation relations to show thatPobeys the
relation you derived in part (a).
e) ExpressPin terms ofa(k) anda†(k).
3: Canonical Quantization of Scalar Fields 44

3.5) Consider a complex (that is, nonhermitian) scalar fieldφwith la-
grangian density
L=−∂μφ†∂μφ−m^2 φ†φ+ Ω 0. (3.37)
a) Show thatφobeys the Klein-Gordon equation.
b) Treatφandφ†as independent fields, and find the conjugate mo-
mentum for each. Compute the hamiltonian density in terms ofthese
conjugate momenta and the fields themselves (but not their time
derivatives).
c) Write the mode expansion ofφas
φ(x) =
∫
dk ̃
[
a(k)eikx+b†(k)e−ikx
]
. (3.38)

Expressa(k) andb(k) in terms ofφandφ†and their time derivatives.
d) Assuming canonical commutation relations for the fields and their
conjugate momenta, find the commutation relations obeyed bya(k)
andb(k) and their hermitian conjugates.
e) Express the hamiltonian in terms ofa(k) andb(k) and their her-
mitian conjugates. What value must Ω 0 have in order for the ground
state to have zero energy?
4: The Spin-Statistics Theorem 45

4 The Spin-Statistics Theorem (3)
Prerequisite: 3
Let us consider a theory of free, spin-zero particles specified by the hamil-
tonian
H 0 =

∫
dk ω a ̃ †(k)a(k), (4.1)
whereω= (k^2 +m^2 )^1 /^2 , and either the commutation or anticommutation
relations

[a(k),a(k′)]∓= 0,
[a†(k),a†(k′)]∓= 0,
[a(k),a†(k′)]∓= (2π)^32 ω δ^3 (k−k′). (4.2)
Of course, if we want a theory of bosons, we should use commutators, and
if we want fermions, we should use anticommutators.
Now let us consider adding terms to the hamiltonian that willresult in
local, Lorentz invariantinteractions. In order to do this, it is convenient to
define a nonhermitian field,

φ+(x,0)≡
∫
dk e ̃ ik·xa(k), (4.3)
and its hermitian conjugate

φ−(x,0)≡
∫
dk e ̃ −ik·xa†(k). (4.4)
These are then time-evolved withH 0 :

φ+(x,t) =eiH^0 tφ+(x,0)e−iH^0 t=
∫
dk e ̃ ikxa(k),
φ−(x,t) =eiH^0 tφ−(x,0)e−iH^0 t=
∫
dk e ̃ −ikxa†(k). (4.5)
Note that the usual hermitian free fieldφ(x) is just the sum of these:
φ(x) =φ+(x) +φ−(x).
For a proper orthochronous Lorentz transformation Λ, we have

U(Λ)−^1 φ(x)U(Λ) =φ(Λ−^1 x). (4.6)
This implies that the particle creation and annihilation operators transform
as

U(Λ)−^1 a(k)U(Λ) =a(Λ−^1 k),
U(Λ)−^1 a†(k)U(Λ) =a†(Λ−^1 k). (4.7)
4: The Spin-Statistics Theorem 46

This, in turn, implies thatφ+(x) andφ−(x) are Lorentz scalars:

U(Λ)−^1 φ±(x)U(Λ) =φ±(Λ−^1 x). (4.8)
We will then have local, Lorentz invariant interactions if we take the in-
teraction lagrangian densityL 1 to be a hermitian function ofφ+(x) and
φ−(x).
To proceed we need to recall some facts about time-dependentpertur-
bation theory in quantum mechanics. The transition amplitudeTf←ito
start with an initial state|i〉at timet=−∞and end with a final state|f〉
at timet= +∞is

Tf←i=〈f|T exp
[
−i
∫+∞
−∞
dt HI(t)
]
|i〉, (4.9)
whereHI(t) is the perturbing hamiltonian in theinteraction picture,

HI(t) = exp(+iH 0 t)H 1 exp(−iH 0 t), (4.10)
H 1 is the perturbing hamiltonian in the Schr ̈odinger picture,and T is the
time ordering symbol: a product of operators to its right is to be ordered,
not as written, but with operators at later times to the left of those at earlier
times. We writeH 1 =

∫
d^3 xH 1 (x,0), and specifyH 1 (x,0) as a hermitian
function ofφ+(x,0) andφ−(x,0). Then, using eqs. (4.5) and (4.10), we
can see that, in the interaction picture, the perturbing hamiltonian density
HI(x,t) is simply given by the same function ofφ+(x,t) andφ−(x,t).
Now we come to the key point: for the transition amplitudeTf←ito
be Lorentz invariant, the time ordering must beframe independent. The
time ordering of two spacetime pointsx andx′is frame independent if
their separation istimelike; this means that the interval between them is
negative, (x−x′)^2 <0. Two spacetime points whose separation isspacelike,
(x−x′)^2 >0, can have different temporal ordering in different frames. In
order to avoidTf←ibeing different in different frames, we must then require

[HI(x),HI(x′)] = 0 whenever (x−x′)^2 > 0. (4.11)
Obviously, [φ+(x),φ+(x′)]∓= [φ−(x),φ−(x′)]∓= 0. However,

[φ+(x),φ−(x′)]∓=
∫
dk ̃dk ̃′ei(kx−k′x′)[a(k),a†(k′)]∓
=
∫
dk e ̃ ik(x−x′)
=
m
4 π^2 r
K 1 (mr)
≡C(r). (4.12)
4: The Spin-Statistics Theorem 47

In the next-to-last line, we have taken (x−x′)^2 =r^2 >0, andK 1 (z) is
a modified Bessel function. (This Lorentz-invariant integral is most easily
evaluated in the frame wheret′=t.) The functionC(r) isnotzero for any
r >0. (Not even whenm= 0; in this case,C(r) = 1/ 4 π^2 r^2 .) On the other
hand,HI(x) must involve bothφ+(x) andφ−(x), by hermiticity. Thus,
generically, we will not be able to satisfy eq. (4.11).
To resolve this problem, let us try using only particular linear combi-
nations ofφ+(x) andφ−(x). Define

φλ(x)≡φ+(x) +λφ−(x),
φ†λ(x)≡φ−(x) +λ∗φ+(x), (4.13)
whereλis an arbitrary complex number. We then have

[φλ(x),φ†λ(x′)]∓= [φ+(x),φ−(x′)]∓+|λ|^2 [φ−(x),φ+(x′)]∓
= (1∓|λ|^2 )C(r) (4.14)
and

[φλ(x),φλ(x′)]∓=λ[φ+(x),φ−(x′)]∓+λ[φ−(x),φ+(x′)]∓
=λ(1∓1)C(r). (4.15)
Thus, if we wantφλ(x) to either commute or anticommute with bothφλ(x′)
andφ†λ(x′) at spacelike separations, we must choose|λ|= 1,andwe must
choose commutators. Then (and only then), we can build a suitableHI(x)
by making it a hermitian function ofφλ(x).
But this has simply returned us to the theory of a real scalar field,
because, forλ=eiα, e−iα/^2 φλ(x) is hermitian. In fact, if we make the
replacementsa(k)→e+iα/^2 a(k) anda†(k)→e−iα/^2 a†(k), then the com-
mutation relations of eq. (4.2) are unchanged, ande−iα/^2 φλ(x) =φ(x) =
φ+(x) +φ−(x). Thus, our attempt to start with the creation and annihila-
tion operatorsa†(k) anda(k) as the fundamental objects has simply led us
back to the real, commuting, scalar fieldφ(x) as the fundamental object.
Let us return to thinking ofφ(x) as fundamental, with a lagrangian den-
sity given by some function of the Lorentz scalarsφ(x) and∂μφ(x)∂μφ(x).
Then, quantization will result in [φ(x),φ(x′)]∓= 0 fort=t′. If we choose
anticommutators, then [φ(x)]^2 = 0 and [∂μφ(x)]^2 = 0, resulting in a trivial
Lthat is at most linear inφ, and independent of ̇φ. This clearly does not
lead to the correct physics.
This situation turns out to generalize to fields of higher spin, in any
number of spacetime dimensions. One choice of quantization(commuta-
tors or anticommutators) always leads to a trivialL, and so this choice

4: The Spin-Statistics Theorem 48

is disallowed. Furthermore, the allowed choice is always commutators for
fields of integer spin, and anticommutators for fields of half-integer spin.
If we try treating the particle creation and annihilation operators as fun-
damental, rather than the fields, we find a situation similar to that of the
spin-zero case, and are led to the reconstruction of a field that must obey
the appropriate quantization scheme.

Reference Notes
This discussion of the spin-statistics theorem follows that ofWeinberg I,
which has more details.

Problems
4.1) Verify eq. (4.12). Verify its limit asm→0.
5: The LSZ Reduction Formula 49

5 The LSZ Reduction Formula (3)
Prerequisite: 3
Let us now consider how to construct appropriate initial andfinal states
for scattering experiments. In the free theory, we can create a state of one
particle by acting on the vacuum state with a creation operator

|k〉=a†(k)| 0 〉, (5.1)
where
a†(k) =−i

∫
d^3 x eikx
↔
∂ 0 φ(x). (5.2)
The vacuum state| 0 〉is annihilated by everya(k),

a(k)| 0 〉= 0, (5.3)
and has unit norm,
〈 0 | 0 〉= 1. (5.4)

The one-particle state|k〉then has the Lorentz-invariant normalization

〈k|k′〉= (2π)^32 ω δ^3 (k−k′), (5.5)
whereω= (k^2 +m^2 )^1 /^2.
Next, let us define a time-independent operator that (in the free theory)
creates a particle localized in momentum space neark 1 , and localized in
position space near the origin:

a† 1 ≡
∫
d^3 k f 1 (k)a†(k), (5.6)
where
f 1 (k)∝exp[−(k−k 1 )^2 / 4 σ^2 ] (5.7)

is an appropriate wave packet, and σis its width in momentum space.
Consider the statea† 1 | 0 〉. If we time evolve this state in the Schr ̈odinger
picture, the wave packet will propagate (and spread out). The particle is
thus localized far from the origin ast→ ±∞. If we consider instead a
state of the forma† 1 a† 2 | 0 〉, wherek 16 =k 2 , then the two particles are widely
separated in the far past.
Let us guess that this still works in the interacting theory.One compli-
cation is thata†(k) will no longer be time independent, and soa† 1 , eq. (5.6),
becomes time dependent as well. Our guess for a suitable initial state of a
scattering experiment is then

|i〉= limt→−∞a† 1 (t)a† 2 (t)| 0 〉. (5.8)
5: The LSZ Reduction Formula 50

By appropriately normalizing the wave packets, we can make〈i|i〉= 1, and
we will assume that this is the case. Similarly, we can consider a final state

|f〉= lim
t→+∞
a† 1 ′(t)a† 2 ′(t)| 0 〉, (5.9)
wherek′ 16 =k′ 2 , and〈f|f〉= 1. This describes two widely separated par-
ticles in the far future. (We could also consider acting withmore creation
operators, if we are interested in the production of some extra particles in
the collision of two.) Now the scattering amplitude is simply given by〈f|i〉.
We need to find a more useful expression for〈f|i〉. To this end, let us
note that

a† 1 (+∞)−a† 1 (−∞) =
∫+∞
−∞
dt ∂ 0 a† 1 (t)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x ∂ 0
(
eikx
↔
∂ 0 φ(x)
)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(∂ 02 +ω^2 )φ(x)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(∂ 02 +k^2 +m^2 )φ(x)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(∂ 02 −
←
∇^2 +m^2 )φ(x)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(∂ 02 −
→
∇^2 +m^2 )φ(x)
=−i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(−∂^2 +m^2 )φ(x).(5.10)
The first equality is just the fundamental theorem of calculus. To get the
second, we substituted the definition ofa† 1 (t), and combined thed^3 xfrom
this definition with thedtto getd^4 x. The third comes from straightforward
evaluation of the time derivatives. The fourth usesω^2 =k^2 +m^2. The fifth
writesk^2 as−∇^2 acting oneik·x. The sixth uses integration by parts to
move the∇^2 onto the fieldφ(x); here the wave packet is needed to avoid a
surface term. The seventh simply identifies∂ 02 −∇^2 as−∂^2.
In free-field theory, the right-hand side of eq. (5.10) is zero, sinceφ(x)
obeys the Klein-Gordon equation. In an interacting theory, with (say)
L 1 =^16 gφ^3 , we have instead (−∂^2 +m^2 )φ=^12 gφ^2. Thus the right-hand
side of eq. (5.10) is not zero in an interacting theory.
Rearranging eq. (5.10), we have

a† 1 (−∞) =a† 1 (+∞) +i
∫
d^3 k f 1 (k)
∫
d^4 x eikx(−∂^2 +m^2 )φ(x). (5.11)
We will also need the hermitian conjugate of this formula, which (after a
little more rearranging) reads

a 1 (+∞) =a 1 (−∞) +i
∫
d^3 k f 1 (k)
∫
d^4 x e−ikx(−∂^2 +m^2 )φ(x). (5.12)
5: The LSZ Reduction Formula 51

Let us return to the scattering amplitude,
〈f|i〉=〈 0 |a 1 ′(+∞)a 2 ′(+∞)a† 1 (−∞)a† 2 (−∞)| 0 〉. (5.13)
Note that the operators are in time order. Thus, if we feel like it, we can
put in atime-ordering symbolwithout changing anything:

〈f|i〉=〈 0 |Ta 1 ′(+∞)a 2 ′(+∞)a† 1 (−∞)a† 2 (−∞)| 0 〉. (5.14)
The symbol T means the product of operators to its right is to be ordered,
not as written, but with operators at later times to the left of those at
earlier times.
Now let us use eqs. (5.11) and (5.12) in eq. (5.14). The time-ordering
symbol automatically moves allai′(−∞)’s to the right, where they anni-
hilate| 0 〉. Similarly, alla†i(+∞)’s move to the left, where they annihilate
〈 0 |.
The wave packets no longer play a key role, and we can take theσ→ 0
limit in eq. (5.7), so thatf 1 (k) =δ^3 (k−k 1 ). The initial and final states
now have a delta-function normalization, the multiparticle generalization
of eq. (5.5). We are left with

〈f|i〉=in+n
′
∫
d^4 x 1 eik^1 x^1 (−∂^21 +m^2 )...
d^4 x′ 1 e−ik
′ 1 x′ 1
(−∂^21 ′+m^2 )...
×〈 0 |Tφ(x 1 )...φ(x′ 1 )...| 0 〉. (5.15)
This formula has been written to apply to the more general case of n
incoming particles andn′outgoing particles; the ellipses stand for similar
factors for each of the other incoming and outgoing particles.
Eq. (5.15) is theLehmann-Symanzik-Zimmermann reduction formula,
or LSZ formula for short. It is one of the key equations of quantum field
theory.
However, our derivation of the LSZ formula relied on the supposition
that the creation operators offreefield theory would work comparably in
theinteractingtheory. This is a rather suspect assumption, and so we must
review it.
Let us consider what we can deduce about the energy and momentum
eigenstates of the interacting theory on physical grounds.First, we assume
that there is a unique ground state| 0 〉, with zero energy and momentum.
The first excited state is a state of a single particle with massm. This
state can have an arbitrary three-momentumk; its energy is thenE =
ω= (k^2 +m^2 )^1 /^2. The next excited state is that of two particles. These
two particles could form a bound state with energylessthan 2m(like the

5: The LSZ Reduction Formula 52

2m
m
0
E
P
Figure 5.1: The exact energy eigenstates in the (P,E) plane. The ground
state is isolated at ( 0 ,0), the one-particle states form an isolated hyperbola
that passes through ( 0 ,m), and the multi-particle continuum lies at and
above the hyperbola that passes through ( 0 , 2 m).

hydrogen atom in quantum electrodynamics), but, to keep things simple, let
us assume that there are no such bound states. Then the lowestpossible
energy of a two-particle state is 2m. However, a two-particle state with
zero total three-momentum can haveany energy above 2m, because the
two particles could have somerelativemomentum that contributes to their
total energy. Thus we are led to a picture of the states of theory as shown
in fig. (5.1).
Now let us consider what happens when we act on the ground state
with the field operatorφ(x). To this end, it is helpful to write

φ(x) = exp(−iPμxμ)φ(0)exp(+iPμxμ), (5.16)
wherePμis the energy-momentum four-vector. (This equation, introduced
in section 2, is just the relativistic generalization of theHeisenberg equa-
tion.) Now let us sandwichφ(x) between the ground state (on the right),
and other possible states (on the left). For example, let us put the ground
state on the left as well. Then we have

〈 0 |φ(x)| 0 〉=〈 0 |e−iPxφ(0)e+iPx| 0 〉
=〈 0 |φ(0)| 0 〉. (5.17)
5: The LSZ Reduction Formula 53

To get the second line, we usedPμ| 0 〉= 0. The final expression is just
a Lorentz-invariant number. Since| 0 〉 is the exact ground state of the
interacting theory, we have (in general) no idea what this number is.
We would like〈 0 |φ(0)| 0 〉 to be zero. This is because we would like
a† 1 (±∞), when acting on| 0 〉, to create a single particle state. We donot
wanta† 1 (±∞) to create a linear combination of a single particle state and
the ground state. But this is precisely what will happen if〈 0 |φ(0)| 0 〉is not
zero.
So, ifv ≡ 〈 0 |φ(0)| 0 〉is not zero, we will shift the field φ(x) by the
constantv. This means that we go back to the lagrangian, and replace
φ(x) everywhere byφ(x) +v. This is just a change of the name of the
operator of interest, and does not affect the physics. However, the shifted
φ(x) obeys, by construction,〈 0 |φ(x)| 0 〉= 0.
Let us now consider〈p|φ(x)| 0 〉, where|p〉is a one-particle state with
four-momentump, normalized according to eq. (5.5). Again using eq. (5.16),
we have

〈p|φ(x)| 0 〉=〈p|e−iPxφ(0)e+iPx| 0 〉
=e−ipx〈p|φ(0)| 0 〉, (5.18)
where〈p|φ(0)| 0 〉is a Lorentz-invariant number. It is a function ofp, but
the only Lorentz-invariant functions ofpare functions ofp^2 , andp^2 is just
the constant−m^2. So〈p|φ(0)| 0 〉is just some number that depends onm
and (presumably) the other parameters in the lagrangian.
We would like〈p|φ(0)| 0 〉to be one. That is what it is in free-field theory,
and we know that, in free-field theory,a† 1 (±∞) creates a correctly normal-
ized one-particle state. Thus, fora† 1 (±∞) to create a correctly normalized
one-particle state in the interacting theory, we must have〈p|φ(0)| 0 〉= 1.
So, if〈p|φ(0)| 0 〉is not equal to one, we will rescale (or, one might say,
renormalize)φ(x) by a multiplicative constant. This is just a change of the
name of the operator of interest, and does not affect the physics. However,
the rescaledφ(x) obeys, by construction,〈p|φ(0)| 0 〉= 1.
Finally, consider〈p,n|φ(x)| 0 〉, where|p,n〉is a multiparticle state with
total four-momentump, andnis short for all other labels (such as relative
momenta) needed to specify this state. We have

〈p,n|φ(x)| 0 〉=〈p,n|e−iPxφ(0)e+iPx| 0 〉
=e−ipx〈p,n|φ(0)| 0 〉
=e−ipxAn(p), (5.19)
whereAn(p) is a function of Lorentz invariant products of the various
(relative and total) four-momenta needed to specify the state. Note that,

5: The LSZ Reduction Formula 54

from fig. (5.1),p^0 = (p^2 +M^2 )^1 /^2 withM≥ 2 m. The invariant massMis
one of the parameters included in the setn.
We would like〈p,n|φ(x)| 0 〉to be zero, because we would likea† 1 (±∞),
when acting on| 0 〉, to create a single particle state. We do not want
a† 1 (±∞) to create any multiparticle states. But this is precisely what may
happen if〈p,n|φ(x)| 0 〉is not zero.
Actually, we are being a little too strict. We really need〈p,n|a† 1 (±∞)| 0 〉
to be zero, and perhaps it will be zero even if〈p,n|φ(x)| 0 〉is not. Also, we
really should testa† 1 (±∞)| 0 〉only againstnormalizablestates. Mathemat-
ically, non-normalizable states cause all sorts of trouble; mathematicians
don’t consider them to be states at all. In physics, this usually doesn’t
bother us, but here we must be especially careful. So let us write

|ψ〉=
∑
n
∫
d^3 p ψn(p)|p,n〉, (5.20)
where theψn(p)’s are wave packets for the total three-momentump. Note
that eq. (5.20) is highly schematic; the sum overnincludes integrals over
continuous parameters like relative momenta.
Now we want to examine

〈ψ|a† 1 (t)| 0 〉=−i
∑
n
∫
d^3 p ψn∗(p)
∫
d^3 k f 1 (k)
∫
d^3 x eikx
↔
∂ 0 〈p,n|φ(x)| 0 〉.
(5.21)
We will take the limitt→ ±∞in a moment. Using eq. (5.19), eq. (5.21)
becomes

〈ψ|a† 1 (t)| 0 〉=−i
∑
n
∫
d^3 p ψn∗(p)
∫
d^3 k f 1 (k)
∫
d^3 x
(
eikx
↔
∂ 0 e−ipx
)
An(p)
=
∑
n
∫
d^3 p ψn∗(p)
∫
d^3 k f 1 (k)
∫
d^3 x(p^0 +k^0 )ei(k−p)xAn(p).
(5.22)
Next we use

∫
d^3 xei(k−p)·x= (2π)^3 δ^3 (k−p) to get
〈ψ|a† 1 (t)| 0 〉=
∑
n
∫
d^3 p(2π)^3 (p^0 +k^0 )ψ∗n(p)f 1 (p)An(p)ei(p
(^0) −k (^0) )t
, (5.23)
wherep^0 = (p^2 +M^2 )^1 /^2 andk^0 = (p^2 +m^2 )^1 /^2.
Now comes the key point. Note thatp^0 is strictly greater thank^0 ,
becauseM≥ 2 m > m. Thus the integrand of eq. (5.23) contains a phase
factor that oscillates more and more rapidly ast→ ±∞. Therefore, by
theRiemann-Lebesgue lemma, the right-hand side of eq. (5.23) vanishes as
t→±∞.

5: The LSZ Reduction Formula 55

Physically, this means that a one-particle wave packet spreads out dif-
ferently than a multiparticle wave packet, and the overlap between them
goes to zero as the elapsed time goes to infinity. Thus, even though our
operatora† 1 (t) creates some multiparticle states that we don’t want, we
can “follow” the one-particle state that we do want by using an appropri-
ate wave packet. By waiting long enough, we can make the multiparticle
contribution to the scattering amplitude as small as we like.
Let us recap. The basic formula for a scattering amplitude interms of
the fields of an interacting quantum field theory is the LSZ formula, which
is worth writing down again:

〈f|i〉=in+n
′∫
d^4 x 1 eik^1 x^1 (−∂^21 +m^2 )...
d^4 x 1 ′e−ik
1 ′x′ 1
(−∂ 12 ′+m^2 )...
×〈 0 |Tφ(x 1 )...φ(x′ 1 )...| 0 〉. (5.24)
The LSZ formula is validprovidedthat the field obeys

〈 0 |φ(x)| 0 〉= 0 and 〈k|φ(x)| 0 〉=e−ikx. (5.25)
These normalization conditions may conflict with our original choice of field
and parameter normalization in the lagrangian. Consider, for example, a
lagrangian originally specified as

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 +^16 gφ^3. (5.26)
After shifting and rescaling (and renaming some parameters), we will have
instead
L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 +^16 Zggφ^3 +Y φ. (5.27)

Here the threeZ’s andY are as yet unknown constants. They must be
chosen to ensure the validity of eq. (5.25); this gives us twoconditions in
four unknowns. We fix the parametermby requiring it to be equal to the
actual mass of the particle (equivalently, the energy of thefirst excited state
relative to the ground state), and we fix the parametergby requiring some
particular scattering cross section to depend ongin some particular way.
(For example, in quantum electrodynamics, the parameter analogous tog
is the electron chargee. The low-energy Coulomb scattering cross section
is proportional toe^4 , with a definite constant of proportionality and no
higher-order corrections; this relationship definese.) Thus we have four
conditions in four unknowns, and it is possible to calculateY and the three
Z’s order by order in powers ofg.
Next, we must develop the tools needed to compute the correlation
functions〈 0 |Tφ(x 1 )...| 0 〉in an interacting quantum field theory.

5: The LSZ Reduction Formula 56

Reference Notes
Useful discussions of the LSZ reduction formula can be foundinBrown,
Itzykson & Zuber,Peskin & Schroeder, andWeinberg I.

Problems
5.1) Work out the LSZ reduction formula for the complex scalar field that
was introduced in problem 3.5. Note that we must specify the type
(aorb) of each incoming and outgoing particle.
6: Path Integrals in Quantum Mechanics 57

6 Path Integrals in Quantum Mechanics
Prerequisite: none
Consider the nonrelativistic quantum mechanics of one particle in one di-
mension; the hamiltonian is

H(P,Q) = 21 mP^2 +V(Q), (6.1)
whereP andQare operators obeying [Q,P] = i. (We set ̄h = 1 for
notational convenience.) We wish to evaluate the probability amplitude for
the particle to start at positionq′at timet′, and end at positionq′′at time
t′′. This amplitude is〈q′′|e−iH(t
′′−t′)
|q′〉, where|q′〉and|q′′〉are eigenstates
of the position operatorQ.
We can also formulate this question in the Heisenberg picture, where op-
erators are time dependent and the state of the system is timeindependent,
as opposed to the more familiar Schr ̈odinger picture. In theHeisenberg pic-
ture, we writeQ(t) =eiHtQe−iHt. We can then define an instantaneous
eigenstate ofQ(t) viaQ(t)|q,t〉=q|q,t〉. These instantaneous eigenstates
can be expressed explicitly as|q,t〉=e+iHt|q〉, whereQ|q〉=q|q〉. Then
our transition amplitude can be written as〈q′′,t′′|q′,t′〉in the Heisenberg
picture.
To evaluate〈q′′,t′′|q′,t′〉, we begin by dividing the time intervalT ≡
t′′−t′intoN+ 1 equal pieces of durationδt=T/(N+ 1). Then introduce
Ncomplete sets of position eigenstates to get

〈q′′,t′′|q′,t′〉=
∫ ∏N
j=1
dqj〈q′′|e−iHδt|qN〉〈qN|e−iHδt|qN− 1 〉...〈q 1 |e−iHδt|q′〉.
(6.2)
The integrals over theq’s all run from−∞to +∞.
Now consider〈q 2 |e−iHδt|q 1 〉. We can use the Campbell-Baker-Hausdorf
formula
exp(A+B) = exp(A) exp(B) exp(−^12 [A,B] +...) (6.3)

to write

exp(−iHδt) = exp[−i(δt/ 2 m)P^2 ] exp[−iδtV(Q)] exp[O(δt^2 )]. (6.4)
Then, in the limit of smallδt, we should be able to ignore the final expo-
nential. Inserting a complete set of momentum states then gives

〈q 2 |e−iHδt|q 1 〉=
∫
dp 1 〈q 2 |e−i(δt/^2 m)P
2
|p 1 〉〈p 1 |e−iδtV(Q)|q 1 〉
=
∫
dp 1 e−i(δt/^2 m)p
(^21)
e−iδtV(q^1 )〈q 2 |p 1 〉〈p 1 |q 1 〉

6: Path Integrals in Quantum Mechanics 58

=
∫ dp
1
2 π
e−i(δt/^2 m)p
(^21)
e−iδtV(q^1 )eip^1 (q^2 −q^1 ).
=
∫
dp 1
2 π
e−iH(p^1 ,q^1 )δteip^1 (q^2 −q^1 ). (6.5)
To get the third line, we used〈q|p〉= (2π)−^1 /^2 exp(ipq).
If we happen to be interested in more general hamiltonians than eq. (6.1),
then we must worry about the ordering of theP andQoperators in any
term that contains both. If we adoptWeyl ordering, where the quantum
hamiltonianH(P,Q) is given in terms of the classical hamiltonianH(p,q)
by
H(P,Q)≡
∫
dx
2 π
dk
2 π
eixP+ikQ
∫
dpdq e−ixp−ikqH(p,q), (6.6)
then eq. (6.5) is not quite correct; in the last line, H(p 1 ,q 1 ) should be
replaced withH(p 1 ,q ̄ 1 ), where ̄q 1 =^12 (q 1 +q 2 ). For the hamiltonian of
eq. (6.1), which is Weyl ordered, this replacement makes no difference in
the limitδt→0.
Adopting Weyl ordering for the general case, we now have
〈q′′,t′′|q′,t′〉=
∫ ∏N
k=1
dqk
∏N
j=0
dpj
2 π
eipj(qj+1−qj)e−iH(pj, ̄qj)δt, (6.7)
where ̄qj =^12 (qj+qj+1),q 0 =q′, andqN+1=q′′. If we now define ̇qj ≡
(qj+1−qj)/δt, and take the formal limit ofδt→0, we get
〈q′′,t′′|q′,t′〉=
∫
DqDpexp
[
i
∫t′′
t′
dt
(
p(t) ̇q(t)−H(p(t),q(t))
)]

. (6.8)

The integration is to be understood as over all paths in phasespace that
start atq(t′) =q′(with an arbitrary value of the initial momentum) and
end atq(t′′) =q′′(with an arbitrary value of the final momentum).
IfH(p,q) is no more than quadratic in the momenta [as is the case for
eq. (6.1)], then the integral overpis gaussian, and can be done in closed
form. If the term that is quadratic inpis independent ofq[as is the case
for eq. (6.1)], then the prefactors generated by the gaussian integrals are
all constants, and can be absorbed into the definition ofDq. The result of
integrating outpis then

〈q′′,t′′|q′,t′〉=
∫
Dq exp
[
i
∫t′′
t′
dt L( ̇q(t),q(t))
]
, (6.9)
whereL( ̇q,q) is computed by first finding the stationary point of thep
integral by solving

0 =
∂
∂p
(
pq ̇−H(p,q)
)
= ̇q−
∂H(p,q)
∂p
(6.10)
6: Path Integrals in Quantum Mechanics 59

forpin terms of ̇qandq, and then plugging this solution back intopq ̇−H
to getL. We recognize this procedure from classical mechanics: we are
passing from the hamiltonian formulation to the lagrangianformulation.
Now that we have eqs. (6.8) and (6.9), what are we going to do with
them? Let us begin by considering some generalizations; letus examine,
for example,〈q′′,t′′|Q(t 1 )|q′,t′〉, wheret′< t 1 < t′′. This is given by

〈q′′,t′′|Q(t 1 )|q′,t′〉=〈q′′|e−iH(t
′′−t 1 )
Qe−iH(t^1 −t
′)
|q′〉. (6.11)
In the path integral formula, the extra operatorQinserted at timet 1 will
simply result in an extra factor ofq(t 1 ). Thus

〈q′′,t′′|Q(t 1 )|q′,t′〉=
∫
DpDq q(t 1 )eiS, (6.12)
whereS=

∫t′′
∫ t′ dt(pq ̇−H). Now let us go in the other direction; consider
DpDq q(t 1 )q(t 2 )eiS. This clearly requires the operatorsQ(t 1 ) andQ(t 2 ),
but their order depends on whethert 1 < t 2 ort 2 < t 1. Thus we have
∫
DpDq q(t 1 )q(t 2 )eiS=〈q′′,t′′|TQ(t 1 )Q(t 2 )|q′,t′〉. (6.13)

where T is thetime ordering symbol: a product of operators to its right is
to be ordered, not as written, but with operators at later times to the left
of those at earlier times. This is significant, because time-ordered products
enter into the LSZ formula for scattering amplitudes.
To further develop these methods, we need another trick: functional
derivatives. We define the functional derivativeδ/δf(t) via

δ
δf(t 1 )
f(t 2 ) =δ(t 1 −t 2 ), (6.14)
whereδ(t) is the Dirac delta function. Also, functional derivativesare
defined to satisfy all the usual rules of derivatives (product rule, chain
rule, etc). Eq. (6.14) can be thought of as the continuous generalization of
(∂/∂xi)xj=δij.
Now, consider modifying the lagrangian of our theory by including ex-
ternal forces acting on the particle:

H(p,q)→H(p,q)−f(t)q(t)−h(t)p(t), (6.15)
wheref(t) andh(t) are specified functions. In this case we will write

〈q′′,t′′|q′,t′〉f,h=
∫
DpDqexp
[
i
∫t′′
t′
dt
(
pq ̇−H+fq+hp
)]
. (6.16)

6: Path Integrals in Quantum Mechanics 60

whereHis the original hamiltonian. Then we have

1
i
δ
δf(t 1 )
〈q′′,t′′|q′,t′〉f,h=
∫
DpDq q(t 1 )ei
∫
dt[pq ̇−H+fq+hp],
1
i
δ
δf(t 1 )
1
i
δ
δf(t 2 )
〈q′′,t′′|q′,t′〉f,h=
∫
DpDq q(t 1 )q(t 2 )ei
∫
dt[pq ̇−H+fq+hp],
1
i
δ
δh(t 1 )
〈q′′,t′′|q′,t′〉f,h=
∫
DpDq p(t 1 )ei
∫
dt[pq ̇−H+fq+hp],
(6.17)
and so on. After we are done bringing down as many factors ofq(ti) or
p(ti) as we like, we can setf(t) =h(t) = 0, and return to the original
hamiltonian. Thus,

〈q′′,t′′|TQ(t 1 )...P(tn)...|q′,t′〉
=
1
i
δ
δf(t 1 )
...
1
i
δ
δh(tn)
...〈q′′,t′′|q′,t′〉f,h
∣∣
∣∣
f=h=0
. (6.18)
Suppose we are also interested in initial and final states other than
position eigenstates. Then we must multiply by the wave functions for
these states, and integrate. We will be interested, in particular, in the
ground state as both the initial and final state. Also, we willtake the
limitst′→−∞andt′′→+∞. The object of our attention is then

〈 0 | 0 〉f,h= limt′→−∞
t′′→+∞
∫
dq′′dq′ψ∗ 0 (q′′)〈q′′,t′′|q′,t′〉f,hψ 0 (q′), (6.19)
whereψ 0 (q) = 〈q| 0 〉is the ground-state wave function. Eq. (6.19) is a
rather cumbersome formula, however. We will, therefore, employ a trick to
simplify it.
Let|n〉denote an eigenstate ofHwith eigenvalueEn. We will suppose
thatE 0 = 0; if this is not the case, we will shiftH by an appropriate
constant. Next we write

|q′,t′〉=eiHt
′
|q′〉
=
∑∞
n=0
eiHt
′
|n〉〈n|q′〉
=
∑∞
n=0
ψn∗(q′)eiEnt
′
|n〉, (6.20)
whereψn(q) = 〈q|n〉is the wave function of thenth eigenstate. Now,
replaceHwith (1−iǫ)Hin eq. (6.20), whereǫis a small positive infinites-
imal. Then, take the limitt′→ −∞of eq. (6.20) withǫheld fixed. Every

6: Path Integrals in Quantum Mechanics 61

state except the ground state is then multiplied by a vanishing exponential
factor, and so the limit is simplyψ 0 ∗(q′)| 0 〉. Next, multiply by an arbi-
trary functionχ(q′), and integrate overq′. The only requirement is that
〈 0 |χ〉 6= 0. We then have a constant times| 0 〉, and this constant can be
absorbed into the normalization of the path integral. A similar analysis of
〈q′′,t′′|=〈q′′|e−iHt
′′
shows that the replacementH→(1−iǫ)Halso picks
out the ground state as the final state in thet′′→+∞limit.
What all this means is that if we use (1−iǫ)Hinstead ofH, we can be
cavalier about the boundary conditions on the endpoints of the path. Any
reasonable boundary conditions will result in the ground state as both the
initial and final state. Thus we have

〈 0 | 0 〉f,h=
∫
DpDqexp
[
i
∫+∞
−∞
dt
(
pq ̇−(1−iǫ)H+fq+hp
)]
. (6.21)

Now let us suppose thatH =H 0 +H 1 , where we can solve for the
eigenstates and eigenvalues ofH 0 , andH 1 can be treated as a perturbation.
Suppressing theiǫ, eq. (6.21) can be written as

〈 0 | 0 〉f,h=
∫
DpDqexp
[
i
∫+∞
−∞
dt
(
pq ̇−H 0 (p,q)−H 1 (p,q) +fq+hp
)]
= exp
[
−i
∫+∞
−∞
dtH 1
(
1
i
δ
δh(t)
,
1
i
δ
δf(t)
)]
×
∫
DpDqexp
[
i
∫+∞
−∞
dt
(
pq ̇−H 0 (p,q) +fq+hp
)]
. (6.22)

To understand the second line of this equation, take the exponential prefac-
tor inside the path integral. Then the functional derivatives (that appear
as the arguments ofH 1 ) just pull out appropriate factors ofp(t) andq(t),
generating the right-hand side of the first line. We assume that we can
compute the functional integral in the second line, since itinvolves only
the solvable hamiltonianH 0. The exponential prefactor can then be ex-
panded in powers ofH 1 to generate a perturbation series.
IfH 1 depends only onq(and not onp), and if we are only interested
in time-ordered products ofQ’s (and notP’s), and ifHis no more than
quadratic inP, and if the term quadratic inP does not involveQ,then
eq. (6.22) can be simplified to

〈 0 | 0 〉f = exp
[
i
∫+∞
−∞
dtL 1
(
1
i
δ
δf(t)
)]
×
∫
Dqexp
[
i
∫+∞
−∞
dt
(
L 0 ( ̇q,q) +fq
)]
. (6.23)

whereL 1 (q) =−H 1 (q).

6: Path Integrals in Quantum Mechanics 62

Reference Notes
Brown andRamond I have especially clear treatments of various aspects
of path integrals. For a careful derivation of themidpoint ruleof eq. (6.7),
seeBerry & Mount.

Problems
6.1) a) Find an explicit formula forDqin eq. (6.9). Your formula should
be of the form Dq =C
∏N
j=1dqj, where Cis a constant that you
should compute.
b) For the case of a free particle,V(Q) = 0, evaluate the path integral
of eq. (6.9) explicitly. Hint: integrate overq 1 , thenq 2 , etc, and look
for a pattern. Express you final answer in terms ofq′,t′,q′′,t′′, and
m. Restore ̄hby dimensional analysis.
c) Compute〈q′′,t′′|q′,t′〉=〈q′′|e−iH(t
′′−t′)
|q′〉by inserting a complete
set of momentum eigenstates, and performing the integral over the
momentum. Compare with your result in part (b).
7: The Path Integral for the Harmonic Oscillator 63

7 The Path Integral for the Harmonic Oscillator (6)
Oscillator
Prerequisite: 6
Consider a harmonic oscillator with hamiltonian

H(P,Q) = 21 mP^2 +^12 mω^2 Q^2. (7.1)
We begin with the formula from section 6 for the ground state to ground
state transition amplitude in the presence of an external force, specialized
to the case of a harmonic oscillator:

〈 0 | 0 〉f=
∫
DpDqexpi
∫+∞
−∞
dt
[
pq ̇−(1−iǫ)H+fq
]
. (7.2)

Looking at eq. (7.1), we see that multiplyingH by 1−iǫis equivalent to
the replacementsm−^1 →(1−iǫ)m−^1 [or, equivalently,m→(1+iǫ)m] and
mω^2 →(1−iǫ)mω^2. Passing to the lagrangian formulation then gives

〈 0 | 0 〉f=
∫
Dq expi
∫+∞
−∞
dt
[
1
2 (1+iǫ)mq ̇
(^2) − 1
2 (1−iǫ)mω
(^2) q (^2) +fq
]

. (7.3)

From now on, we will simplify the notation by settingm= 1.
Next, let us use Fourier-transformed variables,

̃q(E) =
∫+∞
−∞
dt eiEtq(t), q(t) =
∫+∞
−∞
dE
2 π
e−iEtq ̃(E). (7.4)
The expression in square brackets in eq. (7.3) becomes

[
···

]
=
1
2
∫+∞
−∞
dE
2 π
dE′
2 π
e−i(E+E
′)t[(
−(1+iǫ)EE′−(1−iǫ)ω^2
)
q ̃(E)q ̃(E′)
+f ̃(E) ̃q(E′) +f ̃(E′)q ̃(E)
]
. (7.5)

Note that the onlytdependence is now in the prefactor. Integrating overt
then generates a factor of 2πδ(E+E′). Then we can easily integrate over
E′to get

S=
∫+∞
−∞
dt
[
···
]
=
1
2
∫+∞
−∞
dE
2 π
[(
(1+iǫ)E^2 −(1−iǫ)ω^2
)
q ̃(E) ̃q(−E)
+f ̃(E)q ̃(−E) +f ̃(−E) ̃q(E)
]
. (7.6)

7: The Path Integral for the Harmonic Oscillator 64

The factor in large parentheses is equal toE^2 −ω^2 +i(E^2 +ω^2 )ǫ, and we
can absorb the positive coefficient intoǫto getE^2 −ω^2 +iǫ.
Now it is convenient to change integration variables to

x ̃(E) =q ̃(E) +
f ̃(E)
E^2 −ω^2 +iǫ
. (7.7)
Then we get

S=
1
2
∫+∞
−∞
dE
2 π
[
x ̃(E)(E^2 −ω^2 +iǫ)x ̃(−E)−
f ̃(E)f ̃(−E)
E^2 −ω^2 +iǫ
]
. (7.8)

Furthermore, because eq. (7.7) is just a shift by a constant,Dq=Dx. Now
we have

〈 0 | 0 〉f= exp
[
i
2
∫+∞
−∞
dE
2 π
f ̃(E)f ̃(−E)
−E^2 +ω^2 −iǫ
]
×
∫
Dxexp
[
i
2
∫+∞
−∞
dE
2 π
x ̃(E)(E^2 −ω^2 +iǫ)x ̃(−E)
]
. (7.9)

Now comes the key point. The path integral on the second line of
eq. (7.9) is what we get for〈 0 | 0 〉f in the casef = 0. On the other hand,
if there is no external force, a system in its ground state will remain in its
ground state, and so〈 0 | 0 〉f=0= 1. Thus〈 0 | 0 〉fis given by the first line of
eq. (7.9),

〈 0 | 0 〉f= exp
[
i
2
∫+∞
−∞
dE
2 π
f ̃(E)f ̃(−E)
−E^2 +ω^2 −iǫ
]
. (7.10)

We can also rewrite〈 0 | 0 〉fin terms of time-domain variables as

〈 0 | 0 〉f= exp
[i
2
∫+∞
−∞
dtdt′f(t)G(t−t′)f(t′)
]
, (7.11)
where

G(t−t′) =
∫+∞
−∞
dE
2 π
e−iE(t−t
′)
−E^2 +ω^2 −iǫ
. (7.12)
Note thatG(t−t′) is a Green’s function for the oscillator equation of motion:
(
∂^2
∂t^2

+ω^2
)
G(t−t′) =δ(t−t′). (7.13)
This can be seen directly by plugging eq. (7.12) into eq. (7.13) and then
taking theǫ→0 limit. We can also evaluateG(t−t′) explicitly by treating
the integral overEon the right-hand side of eq. (7.12) as a contour integral

7: The Path Integral for the Harmonic Oscillator 65

in the complexEplane, and then evaluating it via the residue theorem.
The result is

G(t−t′) =
i
2 ω
exp
(
−iω|t−t′|
)
. (7.14)

Consider now the formula from section 6 for the time-orderedproduct
of operators. In the case of initial and final ground states, it becomes

〈 0 |TQ(t 1 )...| 0 〉=
1
i
δ
δf(t 1 )
...〈 0 | 0 〉f
∣∣
∣f=0. (7.15)
Using our explicit formula, eq. (7.11), we have

〈 0 |TQ(t 1 )Q(t 2 )| 0 〉=
1
i
δ
δf(t 1 )
1
i
δ
δf(t 2 )
〈 0 | 0 〉f
∣∣
∣f=0
=
1
i
δ
δf(t 1 )
[∫+∞
−∞
dt′G(t 2 −t′)f(t′)
]
〈 0 | 0 〉f
∣∣
∣f=0
=
[
1
iG(t^2 −t^1 ) + (term withf’s)
]
〈 0 | 0 〉f
∣∣
∣
f=0
=^1 iG(t 2 −t 1 ). (7.16)
We can continue in this way to compute the ground-state expectation value
of the time-ordered product of moreQ(t)’s. If the number ofQ(t)’s is odd,
then there is always a left-overf(t) in the prefactor, and so the result is
zero. If the number ofQ(t)’s is even, then we must pair up the functional
derivatives in an appropriate way to get a nonzero result. Thus, for exam-
ple,

〈 0 |TQ(t 1 )Q(t 2 )Q(t 3 )Q(t 4 )| 0 〉=
1
i^2
[
G(t 1 −t 2 )G(t 3 −t 4 )
+G(t 1 −t 3 )G(t 2 −t 4 )
+G(t 1 −t 4 )G(t 2 −t 3 )
]
. (7.17)

More generally,

〈 0 |TQ(t 1 )...Q(t 2 n)| 0 〉=
1
in
∑
pairings
G(ti 1 −ti 2 )...G(ti 2 n− 1 −ti 2 n). (7.18)
Problems
7.1) Starting with eq. (7.12), do the contour integral to verify eq. (7.14).
7.2) Starting with eq. (7.14), verify eq. (7.13).
7: The Path Integral for the Harmonic Oscillator 66

7.3) a) Use the Heisenberg equation of motion,A ̇=i[H,A], to find explicit
expressions forQ ̇ andP ̇. Solve these to get the Heisenberg-picture
operatorsQ(t) andP(t) in terms of the Schr ̈odinger picture operators
QandP.
b) Write the Schr ̈odinger picture operatorsQandPin terms of the
creation and annihilation operatorsaanda†, whereH= ̄hω(a†a+^12 ).
Then, using your result from part (a), write the Heisenberg-picture
operatorsQ(t) andP(t) in terms ofaanda†.
c) Using your result from part (b), and a| 0 〉 =〈 0 |a† = 0, verify
eqs. (7.16) and (7.17).
7.4) Consider a harmonic oscillator in its ground state att=−∞. It is
then then subjected to an external forcef(t). Compute the probabil-
ity|〈 0 | 0 〉f|^2 that the oscillator is still in its ground state att= +∞.
Write your answer as a manifestly real expression, and in terms of
the Fourier transformf ̃(E) =
∫+∞
−∞dte
iEtf(t). Your answer should
not involve any other unevaluated integrals.
8: The Path Integral for Free Field Theory 67

8 The Path Integral for Free Field Theory (3, 7)
Prerequisite: 3, 7
Our results for the harmonic oscillator can be straightforwardly generalized
to a free field theory with hamiltonian density

H 0 =^12 Π^2 +^12 (∇φ)^2 +^12 m^2 φ^2. (8.1)
The dictionary we need is

q(t)−→φ(x,t) (classical field)
Q(t)−→φ(x,t) (operator field)
f(t)−→J(x,t) (classicalsource) (8.2)
The distinction between the classical fieldφ(x) and the corresponding op-
erator field should be clear from context.
To employ theǫtrick, we multiplyH 0 by 1−iǫ. The results are equiv-
alent to replacingm^2 inH 0 withm^2 −iǫ. From now on, for notational
simplicity, we will writem^2 when we really meanm^2 −iǫ.
Let us write down the path integral (also called thefunctional integral)
for our free field theory:

Z 0 (J)≡〈 0 | 0 〉J=
∫
Dφ ei
∫
d^4 x[L 0 +Jφ], (8.3)
where
L 0 =−^12 ∂μφ∂μφ−^12 m^2 φ^2 (8.4)

is the lagrangian density, and

Dφ∝
∏
x
dφ(x) (8.5)
is thefunctional measure. Note that when we saypath integral, we now
mean a path in the space of field configurations.
We can evaluateZ 0 (J) by mimicking what we did for the harmonic
oscillator in section 7. We introduce four-dimensional Fourier transforms,

φ ̃(k) =
∫
d^4 xe−ikxφ(x), φ(x) =
∫ d (^4) k
(2π)^4
eikxφ ̃(k), (8.6)
wherekx=−k^0 t+k·x, andk^0 is an integration variable. Then, starting
withS 0 =
∫
d^4 x[L 0 +Jφ], we get

S 0 =
1
2
∫
d^4 k
(2π)^4
[
−φ ̃(k)(k^2 +m^2 )φ ̃(−k) +J ̃(k)φ ̃(−k) +J ̃(−k)φ ̃(k)
]
, (8.7)
8: The Path Integral for Free Field Theory 68

wherek^2 =k^2 −(k^0 )^2. We now change path integration variables to

χ ̃(k) =φ ̃(k)−
J ̃(k)
k^2 +m^2
. (8.8)
Since this is merely a shift by a constant, we haveDφ=Dχ. The action
becomes

S 0 =
1
2
∫
d^4 k
(2π)^4
[ ̃
J(k)J ̃(−k)
k^2 +m^2
−χ ̃(k)(k^2 +m^2 )χ ̃(−k)
]
. (8.9)

Just as for the harmonic oscillator, the integral overχsimply yields a factor
ofZ 0 (0) =〈 0 | 0 〉J=0= 1. Therefore

Z 0 (J) = exp
[
i
2
∫
d^4 k
(2π)^4
J ̃(k)J ̃(−k)
k^2 +m^2 −iǫ
]
= exp
[
i
2
∫
d^4 xd^4 x′J(x)∆(x−x′)J(x′)
]
. (8.10)

Here we have defined theFeynman propagator,

∆(x−x′) =
∫
d^4 k
(2π)^4
eik(x−x
′)
k^2 +m^2 −iǫ
. (8.11)
The Feynman propagator is a Green’s function for the Klein-Gordon equa-
tion,
(−∂^2 x+m^2 )∆(x−x′) =δ^4 (x−x′). (8.12)

This can be seen directly by plugging eq. (8.11) into eq. (8.12) and then
taking theǫ → 0 limit. We can also evaluate ∆(x−x′) explicitly by
treating thek^0 integral on the right-hand side of eq. (8.11) as a contour
integral in the complexk^0 plane, and then evaluating it via the residue
theorem. The result is

∆(x−x′) =i
∫
dk e ̃ ik·(x−x′)−iω|t−t′|
=iθ(t−t′)
∫
dk e ̃ ik(x−x′)+iθ(t′−t)
∫
dke ̃ −ik(x−x′), (8.13)
whereθ(t) is the unit step function. The integral overdk ̃ can also be
performed in terms of Bessel functions; see section 4.
Now, by analogy with the formula for the ground-state expectation
value of a time-ordered product of operators for the harmonic oscillator,
we have

〈 0 |Tφ(x 1 )...| 0 〉=
1
i
δ
δJ(x 1 )
...Z 0 (J)
∣∣
∣
J=0
. (8.14)
8: The Path Integral for Free Field Theory 69

Using our explicit formula, eq. (8.10), we have

〈 0 |Tφ(x 1 )φ(x 2 )| 0 〉=
1
i
δ
δJ(x 1 )
1
i
δ
δJ(x 2 )
Z 0 (J)
∣∣
∣J=0
=
1
i
δ
δJ(x 1 )
[∫
d^4 x′∆(x 2 −x′)J(x′)
]
Z 0 (J)
∣∣
∣J=0
=
[
1
i∆(x^2 −x^1 ) + (term withJ’s)
]
Z 0 (J)
∣∣
∣J=0
=^1 i∆(x 2 −x 1 ). (8.15)
We can continue in this way to compute the ground-state expectation value
of the time-ordered product of moreφ’s. If the number ofφ’s is odd, then
there is always a left-overJin the prefactor, and so the result is zero. If
the number ofφ’s is even, then we must pair up the functional derivatives
in an appropriate way to get a nonzero result. Thus, for example,

〈 0 |Tφ(x 1 )φ(x 2 )φ(x 3 )φ(x 4 )| 0 〉=
1
i^2
[
∆(x 1 −x 2 )∆(x 3 −x 4 )
+ ∆(x 1 −x 3 )∆(x 2 −x 4 )
+ ∆(x 1 −x 4 )∆(x 2 −x 3 )
]
. (8.16)

More generally,

〈 0 |Tφ(x 1 )...φ(x 2 n)| 0 〉=
1
in
∑
pairings
∆(xi 1 −xi 2 )...∆(xi 2 n− 1 −xi 2 n).(8.17)
This result is known asWick’s theorem.

Problems
8.1) Starting with eq. (8.11), verify eq. (8.12).
8.2) Starting with eq. (8.11), verify eq. (8.13).
8.3) Starting with eq. (8.13), verify eq. (8.12). Note that the time deriva-
tives in the Klein-Gordon wave operator can act on either thefield
(which obeys the Klein-Gordon equation) or the time-ordering step
functions.
8.4) Use eqs. (3.19), (3.29), and (5.3) (and its hermitian conjugate) to
verify the last line of eq. (8.15).
8.5) The retarded and advanced Green’s functions for the Klein-Gordon
wave operator satisfy ∆ret(x−y) = 0 forx^0 ≥y^0 and ∆adv(x−y) = 0
forx^0 ≤y^0. Find the pole prescriptions on the right-hand side of
eq. (8.11) that yield these Green’s functions.
8: The Path Integral for Free Field Theory 70

8.6) LetZ 0 (J) = expiW 0 (J), and evaluate the real and imaginary parts
ofW 0 (J).
8.7) Repeat the analysis of this section for the complex scalar field that was
introduced in problem 3.5, and further studied in problem 5.1. Write
your source term in the formJ†φ+Jφ†, and find an explicit formula,
analogous to eq. (8.10), forZ 0 (J†,J). Write down the appropriate
generalization of eq. (8.14), and use it to compute〈 0 |Tφ(x 1 )φ(x 2 )| 0 〉,
〈 0 |Tφ†(x 1 )φ(x 2 )| 0 〉, and〈 0 |Tφ†(x 1 )φ†(x 2 )| 0 〉. Then verify your re-
sults by using the method of problem 8.4. Finally, give the appropri-
ate generalization of eq. (8.17).
8.8) A harmonic oscillator (in units withm= ̄h= 1) has a ground-state
wave function〈q| 0 〉 ∝e−ωq
(^2) / 2

. Now consider a real scalar fieldφ(x),
and define afield eigenstate|A〉that obeys

φ(x,0)|A〉=A(x)|A〉, (8.18)
where the functionA(x) is everywhere real. For a free-field theory
specified by the hamiltonian of eq. (8.1), Show that theground-state
wave functionalis
〈A| 0 〉∝exp
[
−
1
2
∫ d (^3) k
(2π)^3
ω(k)A ̃(k)A ̃(−k)
]
, (8.19)
whereA ̃(k)≡
∫
d^3 xe−ik·xA(x) andω(k)≡(k^2 +m^2 )^1 /^2.

9: The Path Integral for Interacting Field Theory 71

9 The Path Integral for Interacting Field Theory (8)
Theory
Prerequisite: 8
Let us consider an interacting quantum field theory specified by a la-
grangian of the form

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 +^16 Zggφ^3 +Y φ. (9.1)
As we discussed at the end of section 5, we fix the parametermby requiring
it to be equal to the actual mass of the particle (equivalently, the energy
of the first excited state relative to the ground state), and we fix the pa-
rametergby requiring some particular scattering cross section to depend
ongin some particular way. (We will have more to say about this after we
have learned to calculate cross sections.) We also assume that the field is
normalized by

〈 0 |φ(x)| 0 〉= 0 and 〈k|φ(x)| 0 〉=e−ikx. (9.2)
Here| 0 〉is the ground state, normalized via〈 0 | 0 〉= 1, and|k〉is a state of
one particle with four-momentumkμ, wherek^2 =kμkμ=−m^2 , normalized
via
〈k′|k〉= (2π)^32 k^0 δ^3 (k′−k). (9.3)

Thus we have four conditions (the specified values ofm,g,〈 0 |φ| 0 〉, and
〈k|φ| 0 〉), and we will use these four conditions to determine the values of
the four remaining parameters (Y and the threeZ’s) that appear inL.
Before going further, we should note that this theory (knownasφ^3
theory, pronounced “phi-cubed”) actually has a fatal flaw. The hamiltonian
density is
H=^12 Zφ−^1 Π^2 −Y φ+^12 Zmm^2 φ^2 −^16 Zggφ^3. (9.4)

Classically, we can make this arbitrarily negative by choosing an arbitrarily
large value forφ. Quantum mechanically, this means that this hamiltonian
has no ground state. If we start off nearφ= 0, we can tunnel through the
potential barrier to largeφ, and then “roll down the hill”. However, this
process is invisible in perturbation theory ing. The situation is exactly
analogous to the problem of a harmonic oscillator perturbedby aq^3 term.
This system also has no ground state, but perturbation theory (both time
dependent and time independent) does not “know” this. We will be inter-
ested in eq. (9.1) only as an example of how to do perturbationexpansions
in a simple context, and so we will overlook this problem.
We would like to evaluate the path integral for this theory,

Z(J)≡〈 0 | 0 〉J=
∫
Dφ ei
∫
d^4 x[L 0 +L 1 +Jφ]. (9.5)
9: The Path Integral for Interacting Field Theory 72

We can evaluateZ(J) by mimicking what we did for quantum mechanics
at the end of section 6. Specifically, we can rewrite eq. (9.5)as

Z(J) =ei
∫
d^4 xL 1
( 1
iδJδ(x)
)∫
Dφ ei
∫
d^4 x[L 0 +Jφ].
∝ei
∫
d^4 xL 1
( 1
iδJδ(x)
)
Z 0 (J), (9.6)
whereZ 0 (J) is the result in free-field theory,

Z 0 (J) = exp
[
i
2
∫
d^4 xd^4 x′J(x)∆(x−x′)J(x′)
]
. (9.7)

We have writtenZ(J) as proportional to (rather than equal to) the right-
hand side of eq. (9.6) because theǫtrick does not give us the correct overall
normalization; instead, we must requireZ(0) = 1, and enforce this by hand.
Note that, in eq. (9.7), we have implicitly assumed that

L 0 =−^12 ∂μφ∂μφ−^12 m^2 φ^2 , (9.8)
since this is theL 0 that gives us eq. (9.7). Therefore, the rest ofLmust be
included inL 1. We write

L 1 =^16 Zggφ^3 +Lct,
Lct=−^12 (Zφ−1)∂μφ∂μφ−^12 (Zm−1)m^2 φ^2 +Y φ , (9.9)
whereLctis called thecountertermlagrangian. We expect that, asg→0,
Y →0 andZi→1. In fact, as we will see,Y =O(g) andZi= 1 +O(g^2 ).
In order to make use of eq. (9.7), we will have to compute lots and lots of
functional derivatives ofZ 0 (J). Let us begin by ignoring the counterterms.
We define

Z 1 (J)∝exp
[
i
6
Zgg
∫
d^4 x
(
1
i
δ
δJ(x)
) 3 ]
Z 0 (J), (9.10)
where the constant of proportionality is fixed byZ 1 (0) = 1. We now make
a dual Taylor expansion in powers ofgandJto get

Z 1 (J)∝
∑∞
V=0
1
V!
[
iZgg
6
∫
d^4 x
(
1
i
δ
δJ(x)
) 3 ]V
×
∑∞
P=0
1
P!
[
i
2
∫
d^4 y d^4 z J(y)∆(y−z)J(z)
]P
. (9.11)

If we focus on a term in eq. (9.11) with particular values ofV andP, then
the number of surviving sources (after we take all the functional derivatives)

9: The Path Integral for Interacting Field Theory 73

S = 2^3 S = 2 x 3!
Figure 9.1: All connected diagrams withE= 0 andV = 2.
4 3
S = 2^4
(^) S = 4!
S = 2 x 3!^3
S = 2 S = 2
Figure 9.2: All connected diagrams withE= 0 andV = 4.
isE= 2P− 3 V. (HereEstands forexternal, a terminology that should
become clear by the end of the next section;V stands forvertexandPfor
propagator.) The overall phase factor of such a term is theniV(1/i)^3 ViP=
iV+E−P, and the 3V functional derivatives can act on the 2P sources in
(2P)!/(2P− 3 V)! different combinations. However, many of the resulting
expressions are algebraically identical.
To organize them, we introduceFeynman diagrams. In these diagrams,
a line segment (straight or curved) stands for a propagator^1 i∆(x−y), a
filled circle at one end of a line segment for a sourcei
∫
d^4 xJ(x), and a
vertex joining three line segments foriZgg
∫
d^4 x. Sets of diagrams with
different values ofEandV are shown in figs. (9.1–9.11).
To count the number of terms on the right-hand side of eq. (9.11) that
result in a particular diagram, we first note that, in each diagram, the num-
ber of lines isP and the number of vertices isV. We can rearrange the
three functional derivatives from a particular vertex without changing the
resulting diagram; this yields a counting factor of 3! for each vertex. Also,
we can rearrange the vertices themselves; this yields a counting factor of
V!. Similarly, we can rearrange the two sources at the ends of aparticular
propagator without changing the resulting diagram; this yields a counting

9: The Path Integral for Interacting Field Theory 74

factor of 2! for each propagator. Also, we can rearrange the propagators
themselves; this yields a counting factor ofP!. All together, these count-
ing factors neatly cancel the numbers from the dual Taylor expansions in
eq. (9.11).
However, this procedure generally results in an overcounting of the num-
ber of terms that give identical results. This happens when some rearrange-
ment of derivatives gives thesamematch-up to sources as some rearrange-
ment of sources. This possibility is always connected to some symmetry
property of the diagram, and so the factor by which we have overcounted
is called thesymmetry factor. The figures show the symmetry factorSof
each diagram.
Consider, for example, the second diagram of fig. (9.1). The three prop-
agators can be rearranged in 3! ways, and all these rearrangements can
be duplicated by exchanging the derivatives at the vertices. Furthermore
the endpoints of each propagator can be simultaneously swapped, and the
effect duplicated by swapping the two vertices. Thus,S= 2×3! = 12.
Let us consider two more examples. In the first diagram of fig. (9.6),
the exchange of the two external propagators (along with their attached
sources) can be duplicated by exchanging all the derivatives at one vertex
for those at the other, and simultaneously swapping the endpoints of each
semicircular propagator. Also, the effect of swapping the top and bottom
semicircular propagators can be duplicated by swapping thecorresponding
derivatives at each vertex. Thus, the symmetry factor isS= 2×2 = 4.
In the diagram of fig. (9.10), we can exchange derivatives to match swaps
of the top and bottom external propagators on the left, or thetop and
bottom external propagators on the right, or the set of external propagators
on the left with the set of external propagators on the right. Thus, the
symmetry factor isS= 2× 2 ×2 = 8.
The diagrams in figs. (9.1–9.11) are allconnected: we can trace a path
through the diagram between any two points on it. However, these are
not the only contributions toZ(J). The most general diagram consists of
a product of several connected diagrams. LetCIstand for a particular
connected diagram, including its symmetry factor. A general diagramD
can then be expressed as

D=
1
SD
∏
I
(CI)nI , (9.12)
wherenIis an integer that counts the number ofCI’s inD, andSDis the
additionalsymmetry factor forD(that is, the part of the symmetry factor
that is not already accounted for by the symmetry factors already included
in each of the connected diagrams). We now need to determineSD.

9: The Path Integral for Interacting Field Theory 75

S = 2
Figure 9.3: All connected diagrams withE= 1 andV = 1.
S = 2^2 S = 2^2 S = 2^3
Figure 9.4: All connected diagrams withE= 1 andV = 3.
S = 2
Figure 9.5: All connected diagrams withE= 2 andV = 0.
S = 2^2
S = 2^2
Figure 9.6: All connected diagrams withE= 2 andV = 2.
9: The Path Integral for Interacting Field Theory 76

Since we have already accounted for propagator and vertex rearrange-
mentswithineachCI, we need to consider only exchanges of propagators
and vertices amongdifferentconnected diagrams. These can leave the total
diagramDunchanged only if (1) the exchanges are made among different
butidenticalconnected diagrams, and only if (2) the exchanges involveall
of the propagators and vertices in a given connected diagram. If there are
nIfactors ofCIinD, there arenI! ways to make these rearrangements.
Overall, then, we have
SD=

∏
I
nI!. (9.13)
NowZ 1 (J) is given (up to an overall normalization) by summing all dia-
gramsD, and eachDis labeled by the integersnI. Therefore

Z 1 (J)∝
∑
{nI}
D
∝
∑
{nI}
∏
I
1
nI!
(CI)nI
∝
∏
I
∑∞
nI=0
1
nI!
(CI)nI
∝
∏
I
exp (CI)
∝exp (
∑
ICI). (9.14)
Thus we have a remarkable result:Z 1 (J) is given by the exponential of the
sum ofconnecteddiagrams. This makes it easy to impose the normalization
Z 1 (0) = 1: we simply omit thevacuum diagrams(those with no sources),
like those of figs. (9.1) and (9.2). We then have

Z 1 (J) = exp[iW 1 (J)], (9.15)
where we have defined
iW 1 (J)≡

∑
I 6 ={ 0 }
CI, (9.16)
and the notationI 6 ={ 0 }means that the vacuum diagrams are omitted
from the sum, so thatW 1 (0) = 0.^1
Were it not for the counterterms inL 1 , we would haveZ(J) =Z 1 (J).
Let us see what we would get if this was, in fact, the case. In particular, let
us compute the vacuum expectation value of the fieldφ(x), which is given

(^1) We have included a factor ofion the left-hand side of eq. (9.16) because thenW 1 (J)
is real in free-field theory; see problem 8.6.

9: The Path Integral for Interacting Field Theory 77

S = 2

3
S = 2^3

S = 2^3
S = 2^4
S = 2^2 S = 2^2

S = 2

S = 2^2
3
S = 2 2

Figure 9.7: All connected diagrams withE= 2 andV = 4.
S = 3!
Figure 9.8: All connected diagrams withE= 3 andV = 1.
9: The Path Integral for Interacting Field Theory 78

S = 3! S = 2 (^2) S = 2 2
Figure 9.9: All connected diagrams withE= 3 andV = 3.

S = 2^3
Figure 9.10: All connected diagrams withE= 4 andV = 2.
2
S = 2^3
S = 2^4
S = 2^4
S = 2
S = 2^2
S = 2^2
Figure 9.11: All connected diagrams withE= 4 andV = 4.
9: The Path Integral for Interacting Field Theory 79

S = 1 S = 2 S = 2 S = 2
Figure 9.12: All connected diagrams withE= 1,X≥1 (whereXis the
number of one-point vertices from the linear counterterm),andV+X≤3.

by

〈 0 |φ(x)| 0 〉=
1
i
δ
δJ(x)
Z 1 (J)
∣∣
∣∣
J=0
=
δ
δJ(x)
W 1 (J)
∣∣
∣∣
J=0
. (9.17)
This expression is then the sum of all diagrams [such as thosein figs. (9.3)
and (9.4)] that have a single source, with the source removed:

〈 0 |φ(x)| 0 〉=^12 ig
∫
d^4 y^1 i∆(x−y)^1 i∆(y−y) +O(g^3 ). (9.18)
Here we have setZg= 1 in the first term, sinceZg= 1+O(g^2 ). We see the
vacuum-expectation value ofφ(x) is not zero, as is required for the validity
of the LSZ formula. To fix this, we must introduce the countertermY φ.
Including this term in the interaction lagrangianL 1 introduces a new kind
of vertex, one where a single line segment ends; the corresponding vertex
factor isiY

∫
d^4 y. The simplest diagrams including this new vertex are
shown in fig. (9.12), with a cross symbolizing the vertex.
AssumingY =O(g), only the first diagram in fig. (9.12) contributes at
O(g), and we have

〈 0 |φ(x)| 0 〉=
(
iY+^12 (ig)^1 i∆(0)
)∫
d^4 y^1 i∆(x−y) +O(g^3 ). (9.19)
Thus, in order to have〈 0 |φ(x)| 0 〉= 0, we should choose

Y=^12 ig∆(0) +O(g^3 ). (9.20)
The factor ofiis disturbing, becauseY must be a real number: it is the
coefficient of a hermitian operator in the hamiltonian, as seen in eq. (9.4).
Therefore, ∆(0) must be purely imaginary, or we are in trouble. We have

∆(0) =
∫ d (^4) k
(2π)^4

1
k^2 +m^2 −iǫ
. (9.21)
9: The Path Integral for Interacting Field Theory 80

From eq. (9.21), it is not immediately obvious whether or not∆(0) is purely
imaginary, but eq. (9.21) does reveal another problem: the integral diverges
at largek. This is another example of anultraviolet divergence, similar to
the one we encountered in section 3 when we computed the zero-point
energy of the field.
To make some progress, we introduce anultraviolet cutoffΛ, which we
assume is much larger thanmand any other energy of physical interest.
Modifications to the propagator above some cutoff may be well justified
physically; for example, quantum fluctuations in spacetime itself should
become important above thePlanck scale, which is given by the inverse
square root of Newton’s constant, and has the numerical value of 10^19 GeV
(compared to, say, the proton mass, which is 1 GeV).
In order to retain the Lorentz-transformation properties of the propa-
gator, we implement the ultraviolet cutoff in a more subtle way than we
did in section 3; specfically, we make the replacement

∆(x−y)→
∫
d^4 k
(2π)^4
eik(x−y)
k^2 +m^2 −iǫ
(
Λ^2
k^2 + Λ^2 −iǫ
) 2
. (9.22)

The integral is now convergent, and we can evaluate the modified ∆(0)
with the methods of section 14; for Λ≫m, the result is

∆(0) =
i
16 π^2
Λ^2. (9.23)
ThusY is real, as required. If we like, we can now formally take the limit
Λ→ ∞. The parameterY becomes infinite, but〈 0 |φ(x)| 0 〉remains zero,
at least to this order ing.
It may be disturbing to have a parameter in the lagrangian that is
formally infinite. However, such parameters are not directly measurable,
and so need not obey our preconceptions about their magnitudes. Also, it
is important to remember thatY includes a factor ofg; this means that we
can expand in powers ofY as part of our general expansion in powers ofg.
When we compute something measurable (like a scattering cross section),
all the formally infinite numbers will cancel in a well-defined way, leaving
behind finite coefficients for the various powers ofg. We will see how this
works in detail in sections 14–20.
As we go to higher orders ing, things become more complicated, but
in principle the procedure is the same. Thus, atO(g^3 ), we sum up the
diagrams of figs. (9.4) and (9.12), and then add toY whateverO(g^3 ) term
is needed to maintain〈 0 |φ(x)| 0 〉 = 0. In this way we can determine the
value ofY order by order in powers ofg.
Once this is done, there is a remarkable simplification. Our adjustment
ofY to keep〈 0 |φ(x)| 0 〉= 0 means that the sum of all connected diagrams

9: The Path Integral for Interacting Field Theory 81

Figure 9.13: All connected diagrams without tadpoles withE ≤4 and
V ≤4.

with a single source is zero. Consider now that same infinite set of diagrams,
but replace the single source in each of them with some other subdiagram.
Here is the point:no matter what this replacement subdiagram is, the sum
of all these diagrams is still zero.Therefore, we need not bother to compute
any of them! The rule is this: ignore any diagram that, when a single line is
cut, falls into two parts,one of which has no sources. All of these diagrams
(known astadpoles) are canceled by theY counterterm, no matter what
subdiagram they are attached to. The diagrams that remain (and need to
be computed!) are shown in fig. (9.13).
We turn next to the remaining two counterterms. For notational sim-
plicity we define
A=Zφ− 1 , B=Zm− 1 , (9.24)

9: The Path Integral for Interacting Field Theory 82

and recall that we expect each of these to beO(g^2 ). We now have

Z(J) = exp
[
−
i
2
∫
d^4 x
(
1
i
δ
δJ(x)
)(
−A∂^2 x+Bm^2
)( 1
i
δ
δJ(x)
)]
Z 1 (J).
(9.25)
We have integrated by parts to put both∂x’s onto oneδ/δJ(x). (Note that
the time derivatives in this interaction should really be treated by including
an extra source term for the conjugate momentum Π = ̇φ. However, the
space derivatives are correctly treated, and then the time derivatives must
work out comparably by Lorentz invariance.)
Eq. (9.25) results in a new vertex at which two lines meet. Thecorre-
sponding vertex factor is (−i)

∫
d^4 x(−A∂x^2 +Bm^2 ); the∂x^2 acts on thexin
one or the other (but not both) propagators. (Which one does not matter,
and can be changed via integration by parts.) Diagramatically, all we need
do is sprinkle these new vertices onto the propagators in ourexisting dia-
grams. How many of these vertices we need to add depends on theorder
ingwe are working to achieve.
This completes our calculation ofZ(J) inφ^3 theory. We express it as

Z(J) = exp[iW(J)], (9.26)
whereW(J) is given by the sum of all connected diagrams with no tad-
poles and at least two sources, and including the counterterm vertices just
discussed.
Now that we haveZ(J), we must find out what we can do with it.

Problems
9.1) Compute the symmetry factor for each diagram in fig. (9.13). (You
can then check your answers by consulting the earlier figures.)
9.2) Consider a real scalar field withL=L 0 +L 1 , where
L 0 =−^12 ∂μφ∂μφ−^12 m^2 φ^2 ,
L 1 =− 241 Zλλφ^4 +Lct,
Lct=−^12 (Zφ−1)∂μφ∂μφ−^12 (Zm−1)m^2 φ^2.
a) What kind of vertex appears in the diagrams for this theory(that
is, how many line segments does it join?), and what is the associated
vertex factor?
b) Ignoring the counterterms, draw all the connected diagrams with
1 ≤E≤4 and 0≤V ≤2, and find their symmetry factors.
c) Explain why we did not have to include a counterterm linearinφ
to cancel tadpoles.
9: The Path Integral for Interacting Field Theory 83

9.3) Consider a complex scalar field (see problems 3.5, 5.1, and 8.7) with
L=L 0 +L 1 , where
L 0 =−∂μφ†∂μφ−m^2 φ†φ ,
L 1 =−^14 Zλλ(φ†φ)^2 +Lct,
Lct=−(Zφ−1)∂μφ†∂μφ−(Zm−1)m^2 φ†φ.
This theory has two kinds of sources, JandJ†, and so we need a
way to tell which is which when we draw the diagrams. Rather than
labeling the source blobs with aJorJ†, we will indicate which is
which by putting an arrow on the attached propagator that points
towardsthe source if it is aJ†, andawayfrom the source if it is aJ.
a) What kind of vertex appears in the diagrams for this theory, and
what is the associated vertex factor? Hint: your answer should involve
those arrows!
b) Ignoring the counterterms, draw all the connected diagrams with
1 ≤E≤4 and 0≤V ≤2, and find their symmetry factors. Hint:
the arrows are important!
9.4) Consider the integral
expW(g,J)≡
1
√
2 π
∫+∞
−∞
dxexp
[
−^12 x^2 +^16 gx^3 +Jx
]
. (9.27)

This integral does not converge, but it can be used to generate a joint
power series ingandJ,
W(g,J) =
∑∞
V=0
∑∞
E=0
CV,EgVJE. (9.28)
a) Show that
CV,E=
∑
I
1
SI
, (9.29)
where the sum is over all connected Feynman diagrams withEsources
andV three-point vertices, andSIis the symmetry factor for each
diagram.
b) Use eqs. (9.27) and (9.28) to computeCV,EforV ≤4 andE≤5.
(This is most easily done with a symbolic manipulation program like
Mathematica.) Verify that the symmetry factors given in figs. (9.1–
9.11) satisfy the sum rule of eq. (9.29).
9: The Path Integral for Interacting Field Theory 84

c) Now considerW(g,J+Y), withY fixed by the “no tadpole” con-
dition
∂
∂J
W(g,J+Y)
∣∣
∣∣
J=0
= 0. (9.30)
Then write
W(g,J+Y) =
∑∞
V=0
∑∞
E=0
C ̃V,EgVJE. (9.31)
Show that
C ̃V,E=∑
I
1
SI
, (9.32)
where the sum is over all connected Feynman diagrams withEsources
andV three-point vertices andno tadpoles, andSIis the symmetry
factor for each diagram.
d) LetY =a 1 g+a 3 g^3 +..., and use eq. (9.30) to determinea 1 and
a 3. ComputeC ̃V,EforV ≤4 andE≤4. Verify that the symmetry
factors for the diagrams in fig. (9.13) satisfy the sum rule ofeq. (9.32).
9.5)The interaction picture.In this problem, we will derive a formula for
〈 0 |Tφ(xn)...φ(x 1 )| 0 〉without using path integrals. Suppose we have
a hamiltonian densityH=H 0 +H 1 , whereH 0 =^12 Π^2 +^12 (∇φ)^2 +
1
2 m
(^2) φ (^2) , andH 1 is a function of Π(x,0) andφ(x,0) and their spatial
derivatives. (It should be chosen to preserve Lorentz invariance, but
we will not be concerned with this issue.) We add a constant toH
so thatH| 0 〉= 0. Let|∅〉be the ground state ofH 0 , with a constant
added toH 0 so thatH 0 |∅〉= 0. (H 1 is then defined asH−H 0 .) The
Heisenberg-picture field is
φ(x,t)≡eiHtφ(x,0)e−iHt. (9.33)
We now define theinteraction-picturefield
φI(x,t)≡eiH^0 tφ(x,0)e−iH^0 t. (9.34)
a) Show thatφI(x) obeys the Klein-Gordon equation, and hence is a
free field.
b) Show thatφ(x) = U†(t)φI(x)U(t), whereU(t) ≡eiH^0 te−iHt is
unitary.
c) Show thatU(t) obeys the differential equationidtdU(t) =HI(t)U(t),
whereHI(t) =eiH^0 tH 1 e−iH^0 tis the interaction hamiltonian in the in-
teraction picture, and the boundary conditionU(0) = 1.

9: The Path Integral for Interacting Field Theory 85

d) IfH 1 is specified by a particular function of the Schr ̈odinger-picture
fields Π(x,0) andφ(x,0), show thatHI(t) is given by the same func-
tion of the interaction-picture fields ΠI(x,t) andφI(x,t).
e) Show that, fort >0,
U(t) = T exp
[
−i
∫t
0
dt′HI(t′)
]
(9.35)
obeys the differential equation and boundary condition of part (c).
What is the comparable expression fort <0? Hint: you may need to
define a new ordering symbol.
f) DefineU(t 2 ,t 1 )≡U(t 2 )U†(t 1 ). Show that, fort 2 > t 1 ,
U(t 2 ,t 1 ) = T exp
[
−i
∫t 2
t 1
dt′HI(t′)
]
. (9.36)

What is the comparable expression fort 1 > t 2?
g) For any time ordering, show thatU(t 3 ,t 1 ) =U(t 3 ,t 2 )U(t 2 ,t 1 ) and
thatU†(t 1 ,t 2 ) =U(t 2 ,t 1 ).
h) Show that
φ(xn)...φ(x 1 ) =U†(tn,0)φI(xn)U(tn,tn− 1 )φI(xn− 1 )
...U(t 2 ,t 1 )φI(x 1 )U(t 1 ,0). (9.37)
i) Show thatU†(tn,0) =U†(∞,0)U(∞,tn) and also thatU(t 1 ,0) =
U(t 1 ,−∞)U(−∞,0).
j) ReplaceH 0 with (1−iǫ)H 0 , and show that〈 0 |U†(∞,0) =〈 0 |∅〉〈∅|
and thatU(−∞,0)| 0 〉=|∅〉〈∅| 0 〉.
k) Show that
〈 0 |φ(xn)...φ(x 1 )| 0 〉=〈∅|U(∞,tn)φI(xn)U(tn,tn− 1 )φI(xn− 1 )...
U(t 2 ,t 1 )φI(x 1 )U(t 1 ,−∞)|∅〉
×|〈∅| 0 〉|^2. (9.38)
l) Show that
〈 0 |Tφ(xn)...φ(x 1 )| 0 〉=〈∅|TφI(xn)...φI(x 1 )e−i
∫
d^4 xHI(x)|∅〉
×|〈∅| 0 〉|^2. (9.39)
m) Show that
|〈∅| 0 〉|^2 = 1/〈∅|Te−i
∫
d^4 xHI(x)|∅〉. (9.40)
9: The Path Integral for Interacting Field Theory 86

Thus we have
〈 0 |Tφ(xn)...φ(x 1 )| 0 〉=
〈∅|TφI(xn)...φI(x 1 )e−i
∫
d^4 xHI(x)|∅〉
〈∅|Te−i
∫
d^4 xHI(x)|∅〉.
(9.41)
We can now Taylor expand the exponentials on the right-hand side
of eq. (9.41), and use free-field theory to compute the resulting corre-
lation functions.
10: Scattering Amplitudes and the Feynman Rules 87

10 Scattering Amplitudes and the Feynman Rules (5, 9)
Rules
Prerequisite: 5, 9
Now that we have an expression forZ(J) = expiW(J), we can take func-
tional derivatives to compute vacuum expectation values oftime-ordered
products of fields. Consider the case of two fields; we define the exact
propagator via
1
i∆(x^1 −x^2 )≡〈^0 |Tφ(x^1 )φ(x^2 )|^0 〉. (10.1)
For notational simplicity let us define

δj≡
1
i
δ
δJ(xj)
. (10.2)
Then we have

〈 0 |Tφ(x 1 )φ(x 2 )| 0 〉=δ 1 δ 2 Z(J)
∣∣
∣
J=0
=δ 1 δ 2 iW(J)
∣∣
∣J=0−δ 1 iW(J)
∣∣
∣J=0δ 2 iW(J)
∣∣
∣J=0
=δ 1 δ 2 iW(J)
∣∣
∣J=0. (10.3)
To get the last line we usedδjW(J)|J=0=〈 0 |φ(xj)| 0 〉= 0. Diagramat-
ically,δ 1 removes a source, and labels the propagator endpointx 1. Thus
1
i∆(x^1 −x^2 ) is given by the sum of diagrams with two sources, with those
sources removed and the endpoints labeledx 1 andx 2. (The labels must be
applied in both ways. If the diagram was originally symmetric on exchange
of the two sources, the associated symmetry factor of 2 is then canceled by
the double labeling.) At lowest order, the only contribution is the “barbell”
diagram of fig. (9.5) with the sources removed. Thus we recover the obvious
fact that^1 i∆(x 1 −x 2 ) =^1 i∆(x 1 −x 2 ) +O(g^2 ). We will take up the subject
of theO(g^2 ) corrections in section 14.
For now, let us go on to compute
〈 0 |Tφ(x 1 )φ(x 2 )φ(x 3 )φ(x 4 )| 0 〉=δ 1 δ 2 δ 3 δ 4 Z(J)

=
[
δ 1 δ 2 δ 3 δ 4 iW
+ (δ 1 δ 2 iW)(δ 3 δ 4 iW)
+ (δ 1 δ 3 iW)(δ 2 δ 4 iW)
+ (δ 1 δ 4 iW)(δ 2 δ 3 iW)
]
J=0
. (10.4)
We have dropped terms that contain a factor of〈 0 |φ(x)| 0 〉= 0. According
to eq. (10.3), the last three terms in eq. (10.4) simply give products of the
exact propagators.

10: Scattering Amplitudes and the Feynman Rules 88

Let us see what happens when these terms are inserted into theLSZ
formula for two incoming and two outgoing particles,

〈f|i〉=i^4
∫
d^4 x 1 d^4 x 2 d^4 x′ 1 d^4 x′ 2 ei(k^1 x^1 +k^2 x^2 −k
′ 1 x′ 1 −k′ 2 x′ 2 )
×(−∂^21 +m^2 )(−∂^22 +m^2 )(−∂ 12 ′+m^2 )(−∂ 22 ′+m^2 )
×〈 0 |Tφ(x 1 )φ(x 2 )φ(x′ 1 )φ(x′ 2 )| 0 〉. (10.5)
If we consider, for example,^1 i∆(x 1 −x′ 1 )^1 i∆(x 2 −x′ 2 ) as one term in the
correlation function in eq. (10.5), we get from this term
∫
d^4 x 1 d^4 x 2 d^4 x′ 1 d^4 x′ 2 ei(k^1 x^1 +k^2 x^2 −k
′ 1 x′ 1 −k′ 2 x′ 2 )
F(x 11 ′)F(x 22 ′)

= (2π)^4 δ^4 (k 1 −k′ 1 ) (2π)^4 δ^4 (k 2 −k′ 2 )F ̃( ̄k 11 ′)F ̃(k ̄ 22 ′), (10.6)
whereF(xij)≡(−∂i^2 +m^2 )(−∂j^2 +m^2 )∆(xij),F ̃(k) is its Fourier transform,
xij′≡xi−x′j, and ̄kij′≡(ki+k′j)/2. The important point is the two delta
functions: these tell us that the four-momenta of the two outgoing particles
(1′and 2′) are equal to the four-momenta of the two incoming particles
(1 and 2). In other words, no scattering has occurred. This isnot the
event whose probability we wish to compute! The other two similar terms
in eq. (10.4) either contribute to “no scattering” events, or vanish due to
factors likeδ^4 (k 1 +k 2 ) (which is zero becausek 10 +k^02 ≥ 2 m >0). In general,
the diagrams that contribute to the scattering process of interest are only
those that arefully connected: every endpoint can be reached from every
other endpoint by tracing through the diagram. These are thediagrams
that arise from all theδ’s acting on a single factor ofW. Therefore, from
here on, we restrict our attention to those diagrams alone. We define the
connectedcorrelation functions via

〈 0 |Tφ(x 1 )...φ(xE)| 0 〉C≡δ 1 ...δEiW(J)
∣∣
∣J=0, (10.7)
and use these instead of〈 0 |Tφ(x 1 )...φ(xE)| 0 〉in the LSZ formula.
Returning to eq. (10.4), we have

〈 0 |Tφ(x 1 )φ(x 2 )φ(x′ 1 )φ(x′ 2 )| 0 〉C=δ 1 δ 2 δ 1 ′δ 2 ′iW
∣∣
∣
J=0
. (10.8)
The lowest-order (ing) nonzero contribution to this comes from the diagram
of fig. (9.10), which has four sources and two vertices. The fourδ’s remove
the four sources; there are 4! ways of matching up theδ’s to the sources.
These 24 diagrams can then be collected into 3 groups of 8 diagrams each;
the 8 diagrams in each group are identical. The 3 distinct diagrams are
shown in fig. (10.1). Note that the factor of 8 neatly cancels the symmetry
factorS= 8 of the diagram with sources.

10: Scattering Amplitudes and the Feynman Rules 89

1 1
2 2
1 1
2
1
2
1
2 2
Figure 10.1: The three tree-level Feynman diagrams that contribute to the
connected correlation function〈 0 |Tφ(x 1 )φ(x 2 )φ(x′ 1 )φ(x′ 2 )| 0 〉C.

This is a general result fortree diagrams(those with no closed loops):
once the sources have been stripped off and the endpoints labeled, each
diagram with a distinct endpoint labeling has an overall symmetry factor
of one. The tree diagrams for a given process represent the lowest-order (in
g) nonzero contribution to that process.
We now have

〈 0 |Tφ(x 1 )φ(x 2 )φ(x′ 1 )φ(x′ 2 )| 0 〉C
= (ig)^2
(
1
i
) 5 ∫
d^4 y d^4 z∆(y−z)
×
[
∆(x 1 −y)∆(x 2 −y)∆(x′ 1 −z)∆(x′ 2 −z)
+ ∆(x 1 −y)∆(x′ 1 −y)∆(x 2 −z)∆(x′ 2 −z)
+ ∆(x 1 −y)∆(x′ 2 −y)∆(x 2 −z)∆(x′ 1 −z)
]
+O(g^4 ). (10.9)
Next, we use eq. (10.9) in the LSZ formula, eq. (10.5). Each Klein-Gordon
wave operator acts on a propagator to give

(−∂^2 i+m^2 )∆(xi−y) =δ^4 (xi−y). (10.10)
The integrals over the external spacetime labelsx 1 , 2 , 1 ′, 2 ′ are then trivial,
and we get

〈f|i〉= (ig)^2

(
1
i
)∫
d^4 y d^4 z∆(y−z)
[
ei(k^1 y+k^2 y−k
′ 1 z−k′ 2 z)
+ei(k^1 y+k^2 z−k
′ 1 y−k′ 2 z)
+ei(k^1 y+k^2 z−k
′ 1 z−k′ 2 y)]
+O(g^4 ). (10.11)
This can be simplified by substituting

∆(y−z) =
∫
d^4 k
(2π)^4
eik(y−z)
k^2 +m^2 −iǫ
(10.12)
10: Scattering Amplitudes and the Feynman Rules 90

into eq. (10.9). Then the spacetime arguments appear only inphase factors,
and we can integrate them to get delta functions:

〈f|i〉=ig^2
∫ d (^4) k
(2π)^4

1
k^2 +m^2 −iǫ
×
[
(2π)^4 δ^4 (k 1 +k 2 +k) (2π)^4 δ^4 (k′ 1 +k′ 2 +k)
+ (2π)^4 δ^4 (k 1 −k 1 ′+k) (2π)^4 δ^4 (k′ 2 −k 2 +k)
+ (2π)^4 δ^4 (k 1 −k 2 ′+k) (2π)^4 δ^4 (k′ 1 −k 2 +k)
]
+O(g^4 )
=ig^2 (2π)^4 δ^4 (k 1 +k 2 −k 1 ′−k′ 2 )
×
[
1
(k 1 +k 2 )^2 +m^2
+
1
(k 1 −k′ 1 )^2 +m^2
+
1
(k 1 −k′ 2 )^2 +m^2
]
+O(g^4 ). (10.13)
In eq. (10.13), we have left out theiǫ’s for notational convenience only;m^2
is reallym^2 −iǫ. The overall delta function in eq. (10.13) tells that that
four-momentum is conserved in the scattering process, which we should, of
course, expect. For a general scattering process, it is thenconvenient to
define a scattering matrix elementT via

〈f|i〉= (2π)^4 δ^4 (kin−kout)iT, (10.14)
wherekinandkoutare the total four-momenta of the incoming and outgoing
particles, respectively.
Examining the calculation which led to eq. (10.13), we can take away
some universal features that lead to a simple set of Feynman rulesfor
computing contributions toiTfor a given scattering process. The Feynman
rules are:

Draw lines (calledexternal lines) for each incoming and each outgoing
particle.
Leave one end of each external line free, and attach the other to a
vertex at which exactly three lines meet. Include extrainternal lines
in order to do this. In this way, draw all possible diagrams that are
topologically inequivalent.
On each incoming line, draw an arrow pointing towards the vertex.
On each outgoing line, draw an arrow pointing away from the vertex.
On each internal line, draw an arrow with an arbitrary direction.
Assign each line its own four-momentum. The four-momentum of
an external line should be the four-momentum of the corresponding
particle.
10: Scattering Amplitudes and the Feynman Rules 91

2
k 2
k 1
k 1 +k 2
k 1
k 2
k 1
k 2
k 1 k 1
k
k
1
2
k 1
k 2
k 1 k
k
k
1
2
Figure 10.2: The tree-levels-,t-, andu-channel diagrams contributing to
iT for two particle scattering.

Think of the four-momenta as flowing along the arrows, and conserve
four-momentum at each vertex. For a tree diagram, this fixes the
momenta on all the internal lines.
The value of a diagram consists of the following factors:
for each external line, 1;
for each internal line with momentumk,−i/(k^2 +m^2 −iǫ);
for each vertex,iZgg.
A diagram withLclosed loops will haveLinternal momenta that are
not fixed by rule #5. Integrate over each of these momentaℓiwith
measured^4 ℓi/(2π)^4.
A loop diagram may have some leftover symmetry factors if there are
exchanges ofinternalpropagators and vertices that leave the diagram
unchanged; in this case, divide the value of the diagram by the sym-
metry factor associated with exchanges of internal propagators and
vertices.
Include diagrams with thecounterterm vertexthat connects two prop-
agators, each with the same four-momentumk. The value of this
vertex is−i(Ak^2 +Bm^2 ), whereA=Zφ−1 andB=Zm−1, and
each isO(g^2 ).
The value ofiTis given by a sum over the values of all these diagrams.
For the two-particle scattering process, the tree diagramsresulting from
these rules are shown in fig. (10.2).
Now that we have our procedure for computing the scattering amplitude
T, we must see how to relate it to a measurable cross section.

Problems
10: Scattering Amplitudes and the Feynman Rules 92

10.1) Use eq. (9.41) of problem 9.5 to rederive eq. (10.9).

10.2) Write down the Feynman rules for the complex scalar field of prob-
lem 9.3. Remember that there are two kinds of particles now (which
we can think of as positively and negatively charged), and that your
rules must have a way of distinguishing them. Hint: the most direct
approach requires two kinds of arrows: momentum arrows (as dis-
cussed in this section) and what we might call “charge” arrows (as
discussed in problem 9.3). Try to find a more elegant approachthat
requires only one kind of arrow.

10.3) Consider a complex scalar fieldφthat interacts with a real scalar
fieldχviaL 1 =gχφ†φ. Use a solid line for theφpropagator and
a dashed line for theχpropagator. Draw the vertex (remember the
arrows!), and find the associated vertex factor.

10.4) Consider a real scalar field withL 1 =^12 gφ∂μφ∂μφ. Find the associ-
ated vertex factor.

10.5) The scattering amplitudes should be unchanged if we make afield
redefinition. Suppose, for example, we have

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 , (10.15)
and we make the field redefinition
φ→φ+λφ^2. (10.16)
Work out the lagrangian in terms of the redefined field, and thecor-
responding Feynman rules. Compute (at tree level) theφφ→φφ
scattering amplitude. You should get zero, because this is afree-field
theory in disguise. (At the loop level, we also have to take into ac-
count the transformation of the functional measureDφ; see section
85.)
11: Cross Sections and Decay Rates 93

11 Cross Sections and Decay Rates (10)
Prerequisite: 10
Now that we have a method for computing the scattering amplitudeT, we
must convert it into something that could be measured in an experiment.
In practice, we are almost always concerned with one of two generic
cases: one incoming particle, for which we compute adecay rate, or two
incoming particles, for which we compute across section. We begin with
the latter.
Let us also specialize, for now, to the case of two outgoing particles as
well as two incoming particles. Inφ^3 theory, we found in section 10 that
in this case we have

T =g^2
[
1
(k 1 +k 2 )^2 +m^2
+
1
(k 1 −k 1 ′)^2 +m^2
+
1
(k 1 −k′ 2 )^2 +m^2
]
+O(g^4 ),
(11.1)
wherek 1 andk 2 are the four-momenta of the two incoming particles,k 1 ′and
k′ 2 are the four-momenta of the two outgoing particles, andk 1 +k 2 =k′ 1 +k′ 2.
Also, these particles are allon shell: k^2 i =−m^2 i. (Here, for later use, we
allow for the possibility that the particles all have different masses.)
Let us think about the kinematics of this process. In thecenter-of-
mass frame, orCM framefor short, we takek 1 +k 2 = 0 , and choosek 1
to be in the +zdirection. Now the only variable left to specify about the
initial state is the magnitude ofk 1. Equivalently, we could specify the total
energy in the CM frame,E 1 +E 2. However, it is even more convenient to
define a Lorentz scalars≡ −(k 1 +k 2 )^2. In the CM frame,sreduces to
(E 1 +E 2 )^2 ;sis therefore called thecenter-of-mass energy squared. Then,
sinceE 1 = (k^21 +m^21 )^1 /^2 andE 2 = (k^21 +m^22 )^1 /^2 , we can solve for|k 1 |in
terms ofs, with the result

|k 1 |=
1
2
√
s
√
s^2 −2(m^21 +m^22 )s+ (m^21 −m^22 )^2 (CM frame). (11.2)
Now consider the two outgoing particles. Since momentum is conserved,
we must havek′ 1 +k′ 2 = 0 , and since energy is conserved, we must also
have (E 1 ′+E′ 2 )^2 =s. Then we find

|k′ 1 |=
1
2
√
s
√
s^2 −2(m^21 ′+m^22 ′)s+ (m^21 ′−m^22 ′)^2 (CM frame). (11.3)
Now the only variable left to specify about the final state is the angleθ
betweenk 1 andk′ 1. However, it is often more convenient to work with the
Lorentz scalart≡−(k 1 −k′ 1 )^2 , which is related toθby

t=m^21 +m^21 ′− 2 E 1 E′ 1 + 2|k 1 ||k′ 1 |cosθ. (11.4)
11: Cross Sections and Decay Rates 94

This formula is valid in any frame.
The Lorentz scalarssandtare two of the threeMandelstam variables,
defined as

s≡ −(k 1 +k 2 )^2 =−(k 1 ′+k′ 2 )^2 ,
t≡ −(k 1 −k′ 1 )^2 =−(k 2 −k′ 2 )^2 ,
u≡ −(k 1 −k′ 2 )^2 =−(k 2 −k′ 1 )^2. (11.5)
The three Mandelstam variables are not independent; they satisfy the linear
relation
s+t+u=m^21 +m^22 +m^21 ′+m^22 ′. (11.6)

In terms ofs,t, andu, we can rewrite eq. (11.1) as

T=g^2
[
1
m^2 −s
+
1
m^2 −t
+
1
m^2 −u
]
+O(g^4 ), (11.7)
which demonstrates the notational utility of the Mandelstam variables.
Now let us consider a different frame, thefixed targetorFT frame(also
sometimes called thelab frame), in which particle #2 is initially at rest:
k 2 = 0. In this case we have

|k 1 |=
1
2 m 2
√
s^2 −2(m^21 +m^22 )s+ (m^21 −m^22 )^2 (FT frame). (11.8)
Note that, from eqs. (11.8) and (11.2),

m 2 |k 1 |FT=
√
s|k 1 |CM. (11.9)
This will be useful later.
We would now like to derive a formula for the differential scattering
cross section. In order to do so, we assume that the whole experiment is
taking place in a big box of volumeV, and lasts for a large timeT. We
should really think about wave packets coming together, butwe will use
some simple shortcuts instead. Also, to get a more general answer, we will
let the number of outgoing particles be arbitrary.
Recall from section 10 that the overlap between the initial and final
states is given by
〈f|i〉= (2π)^4 δ^4 (kin−kout)iT. (11.10)

To get a probability, we must square〈f|i〉, and divide by the norms of the
initial and final states:

P=
|〈f|i〉|^2
〈f|f〉〈i|i〉
. (11.11)
11: Cross Sections and Decay Rates 95

The numerator of this expression is

|〈f|i〉|^2 = [(2π)^4 δ^4 (kin−kout)]^2 |T|^2. (11.12)
We write the square of the delta function as

[(2π)^4 δ^4 (kin−kout)]^2 = (2π)^4 δ^4 (kin−kout)×(2π)^4 δ^4 (0), (11.13)
and note that
(2π)^4 δ^4 (0) =

∫
d^4 xei^0 ·x=V T. (11.14)
Also, the norm of a single particle state is given by

〈k|k〉= (2π)^32 k^0 δ^3 ( 0 ) = 2k^0 V. (11.15)
Thus we have

〈i|i〉= 4E 1 E 2 V^2 , (11.16)
〈f|f〉=
∏n′
j=1
2 k′j^0 V , (11.17)
wheren′is the number of outgoing particles.
If we now divide eq. (11.11) by the elapsed timeT, we get a probability
per unit time

P ̇=(2π)
(^4) δ (^4) (kin−kout)V|T| 2
4 E 1 E 2 V^2
∏n′
j=1^2 k
′ 0
jV

. (11.18)
This is the probability per unit time to scatter into a set of outgoing par-
ticles with precise momenta. To get something measurable, we should sum
each outgoing three-momentumk′jover some small range. Due to the box,
all three-momenta are quantized:k′j= (2π/L)n′j, whereV=L^3 , andn′jis
a three-vector with integer entries. (Here we have assumed periodic bound-
ary conditions, but this choice does not affect the final result.) In the limit
of largeL, we have
∑

n′j
→
V
(2π)^3
∫
d^3 k′j. (11.19)
Thus we should multiplyP ̇ by a factor ofV d^3 k′j/(2π)^3 for each outgoing
particle. Then we get

P ̇=(2π)
(^4) δ (^4) (kin−kout)
4 E 1 E 2 V

|T|^2
∏n′
j=1
̃dk′j, (11.20)
11: Cross Sections and Decay Rates 96

where we have identified the Lorentz-invariant phase-spacedifferential

dk ̃≡ d
(^3) k
(2π)^32 k^0

(11.21)
that we first introduced in section 3.
To convertP ̇ to a differential cross sectiondσ, we must divide by the
incident flux. Let us see how this works in the FT frame, where particle
#2 is at rest. The incident flux is the number of particles per unit volume
that are striking the target particle (#2), times their speed. We have one
incident particle (#1) in a volumeV with speedv=|k 1 |/E 1 , and so the
incident flux is|k 1 |/E 1 V. Dividing eq. (11.20) by this flux cancels the last
factor ofV, and replacesE 1 in the denominator with|k 1 |. We also set
E 2 =m 2 and note that eq. (11.8) gives|k 1 |m 2 as a function ofs;dσwill
be Lorentz invariant if, in other frames, we simply use this function as the
value of|k 1 |m 2. Adopting this convention, and using eq. (11.9), we have

dσ=
1
4 |k 1 |CM
√
s
|T|^2 dLIPSn′(k 1 +k 2 ), (11.22)
where|k 1 |CMis given as a function ofsby eq. (11.2), and we have defined
then′-body Lorentz-invariant phase-space measure

dLIPSn′(k)≡(2π)^4 δ^4 (k−
∑n′
j=1k
′
i)
∏n′
j=1
dk ̃′j. (11.23)
Eq. (11.22) is our final result for the differential cross section for the scat-
tering of two incoming particles inton′outgoing particles.
Let us now specialize to the case of two outgoing particles. We need to
evaluate
dLIPS 2 (k) = (2π)^4 δ^4 (k−k 1 ′−k 2 ′)dk ̃′ 1 dk ̃′ 2 , (11.24)

wherek=k 1 +k 2. SincedLIPS 2 (k) is Lorentz invariant, we can compute
it in any convenient frame. Let us work in the CM frame, wherek=
k 1 +k 2 = 0 andk^0 =E 1 +E 2 =

√
s; then we have
dLIPS 2 (k) =
1
4(2π)^2 E′ 1 E 2 ′
δ(E 1 ′+E′ 2 −
√
s)δ^3 (k′ 1 +k′ 2 )d^3 k′ 1 d^3 k′ 2. (11.25)
We can use the spatial part of the delta function to integrateoverd^3 k′ 2 ,
with the result

dLIPS 2 (k) =
1
4(2π)^2 E 1 ′E′ 2
δ(E 1 ′+E 2 ′−
√
s)d^3 k′ 1 , (11.26)
11: Cross Sections and Decay Rates 97

where now

E′ 1 =
√
k′ 12 +m^21 ′ and E′ 2 =
√
k′ 12 +m^22 ′. (11.27)
Next, let us write
d^3 k′ 1 =|k′ 1 |^2 d|k′ 1 |dΩCM, (11.28)

wheredΩCM= sinθdθ dφis the differential solid angle, andθis the angle
betweenk 1 andk′ 1 in the CM frame. We can carry out the integral over the
magnitude ofk′ 1 in eq. (11.26) using

∫
dxδ(f(x)) =
∑
i|f′(xi)|−^1 , wherexi
satisfiesf(xi) = 0. In our case, the argument of the delta function vanishes
at just one value of|k′ 1 |, the value given by eq. (11.3). Also, the derivative
of that argument with respect to|k′ 1 |is

∂
∂|k′ 1 |
(
E 1 ′+E 2 ′−
√
s
)
=
|k′ 1 |
E 1 ′
+
|k′ 1 |
E 2 ′
=|k′ 1 |
(
E 1 ′+E 2 ′
E′ 1 E 2 ′
)
=
|k′ 1 |
√
s
E′ 1 E′ 2
. (11.29)
Putting all of this together, we get

dLIPS 2 (k) =
|k′ 1 |
16 π^2
√
s
dΩCM. (11.30)
Combining this with eq. (11.22), we have

dσ
dΩCM
=
1
64 π^2 s
|k′ 1 |
|k 1 |
|T|^2 , (11.31)
where|k 1 |and|k′ 1 |are the functions ofsgiven by eqs. (11.2) and (11.3),
anddΩCMis the differential solid angle in the CM frame.
The differential cross section can also be expressed in a frame-independent
manner by noting that, in the CM frame, we can take the differential of
eq. (11.4) at fixedsto get

dt= 2|k 1 ||k′ 1 |dcosθ (11.32)
= 2|k 1 ||k′ 1 |
dΩCM
2 π
. (11.33)
Now we can rewrite eq. (11.31) as

dσ
dt
=
1
64 πs|k 1 |^2
|T|^2 , (11.34)
11: Cross Sections and Decay Rates 98

where|k 1 |is given as a function ofsby eq. (11.2).
We can now transformdσ/dtintodσ/dΩ in any frame we might like
(such as the FT frame) by taking the differential of eq. (11.4)in that frame.
In general, though,|k′ 1 |depends onθas well ass, so the result is more
complicated than it is in eq. (11.32) for the CM frame.
Returning to the general case ofn′outgoing particles, we can define a
Lorentz invarianttotal cross sectionby integrating completely over all the
outgoing momenta, and dividing by an appropriatesymmetry factorS. If
there aren′iidentical outgoing particles of typei, then

S=
∏
i
n′i!, (11.35)
and
σ=

1
S
∫
dσ , (11.36)
wheredσis given by eq. (11.22). We need the symmetry factor because
merely integrating over all the outgoing momenta indLIPSn′ treats the
final state as being labeled by anordered list of these momenta. But if
some outgoing particles are identical, this is not correct;the momenta of
the identical particles should be specified by anunorderedlist (because, for
example, the statea† 1 a† 2 | 0 〉is identical to the statea† 2 a† 1 | 0 〉). The symmetry
factor provides the appropriate correction.
In the case of two outgoing particles, eq. (11.36) becomes

σ=
1
S
∫
dΩCM
dσ
dΩCM
(11.37)
=
2 π
S
∫+1
− 1
dcosθ
dσ
dΩCM
, (11.38)
whereS= 2 if the two outgoing particles are identical, andS= 1 if they
are distinguishable. Equivalently, we can computeσfrom eq. (11.34) via

σ=
1
S
∫tmax
tmin
dt
dσ
dt
, (11.39)
wheretminandtmaxare given by eq. (11.4) in the CM frame with cosθ=− 1
and +1, respectively. To computeσwith eq. (11.38), we should first express
tanduin terms ofsandθvia eqs. (11.4) and (11.6), and then integrate
overθat fixeds. To computeσwith eq. (11.39), we should first expressu
in terms ofsandtvia eq. (11.6), and then integrate overtat fixeds.
Let us see how all this works for the scattering amplitude ofφ^3 theory,
eq. (11.7). In this case, all the masses are equal, and so, in the CM frame,

11: Cross Sections and Decay Rates 99

E =^12
√
sfor all four particles, and|k′ 1 |=|k 1 |=^12 (s− 4 m^2 )^1 /^2. Then
eq. (11.4) becomes
t=−^12 (s− 4 m^2 )(1−cosθ). (11.40)

From eq. (11.6), we also have

u=−^12 (s− 4 m^2 )(1 + cosθ). (11.41)
Thus|T|^2 is quite a complicated function ofsandθ. In the nonrelativistic
limit,|k 1 |≪mor equivalentlys− 4 m^2 ≪m^2 , we have

T =
5 g^2
3 m^2
[
1 −
8
15
(
s− 4 m^2
m^2
)
+
5
18
(
1 +
27
25
cos^2 θ
)(
s− 4 m^2
m^2
) 2
+...
]
+O(g^4 ). (11.42)
Thus the differential cross section is nearly isotropic. In the extreme rela-
tivistic limit,|k 1 |≫mor equivalentlys≫m^2 , we have

T =
g^2
ssin^2 θ
[
3 + cos^2 θ−
(
(3 + cos^2 θ)^2
sin^2 θ
− 16
)
m^2
s
+...
]
+O(g^4 ). (11.43)
Now the differential cross section is sharply peaked in the forward (θ= 0)
and backward (θ=π) directions.
We can compute the total cross sectionσfrom eq. (11.39). We have in
this casetmin=−(s− 4 m^2 ) andtmax= 0. Since the two outgoing particles
are identical, the symmetry factor isS= 2. Then settingu= 4m^2 −s−t,
and performing the integral in eq. (11.39) overtat fixeds, we get

σ=
g^4
32 πs(s− 4 m^2 )
[
2
m^2
+
s− 4 m^2
(s−m^2 )^2
−
2
s− 3 m^2
+
4 m^2
(s−m^2 )(s− 2 m^2 )
ln
(
s− 3 m^2
m^2
)]
+O(g^6 ). (11.44)
In the nonrelativistic limit, this becomes

σ=
25 g^4
1152 πm^6
[
1 −
79
60
(
s− 4 m^2
m^2
)
+...
]
+O(g^6 ). (11.45)
In the extreme relativistic limit, we get

σ=
g^4
16 πm^2 s^2
[
1 +
7
2
m^2
s
+...
]
+O(g^6 ). (11.46)
11: Cross Sections and Decay Rates 100

These results illustrate how even a very simple quantum fieldtheory can
yield specific predictions for cross sections that could be tested experimen-
tally.
Let us now turn to the other basic problem mentioned at the beginning
of this section: the case of a single incoming particle thatdecayston′other
particles.
We have an immediate conceptual problem. According to our develop-
ment of the LSZ formula in section 5, each incoming and outgoing particle
should correspond to a single-particle state that is an exact eigenstate of
the exact hamiltonian. This is clearly not the case for a particle that can
decay. Referring to fig. (5.1), the hyperbola of such a particle must lie above
the continuum threshold. Strictly speaking, then, the LSZ formula is not
applicable.
A proper understanding of this issue requires a study of loopcorrections
that we will undertake in section 25. For now, we will simply assume that
the LSZ formula continues to hold for a single incoming particle. Then we
can retrace the steps from eq. (11.11) to eq. (11.20); the only change is that
the norm of the initial state is now

〈i|i〉= 2E 1 V (11.47)
instead of eq. (11.16). Identifying the differential decay ratedΓ withP ̇then
gives

dΓ =
1
2 E 1
|T|^2 dLIPSn′(k 1 ), (11.48)
where nows=−k^21 =m^21. In the CM frame (which is now the rest frame of
the initial particle), we haveE 1 =m 1 ; in other frames, the relative factor
ofE 1 /m 1 indΓ accounts for relativistic time dilation of the decay rate.
We can also define a total decay rate by integrating over all the outgoing
momenta, and dividing by the symmetry factor of eq. (11.35):

Γ =
1
S
∫
dΓ. (11.49)
We will compute a decay rate in problem 11.1

Reference Notes
For a derivation with wave packets, seeBrown,Itzykson & Zuber, orPeskin
& Schroeder.

Problems
11: Cross Sections and Decay Rates 101

11.1) a) Consider a theory of a two real scalar fields AandBwith an
interactionL 1 =gAB^2. Assuming thatmA> 2 mB, compute the
total decay rate of theAparticle at tree level.
b) Consider a theory of a real scalar fieldφand a complex scalar field
χwithL 1 =gφχ†χ. Assuming thatmφ> 2 mχ, compute the total
decay rate of theφparticle at tree level.

11.2) ConsiderCompton scattering, in which a massless photon is scattered
by an electron, initially at rest. (This is the FT frame.) In problem
59.1, we will compute|T|^2 for this process (summed over the possible
spin states of the scattered photon and electron, and averaged over
the possible spin states of the initial photon and electron), with the
result

|T|^2 = 32π^2 α^2
[
m^4 +m^2 (3s+u)−su
(m^2 −s)^2
+
m^4 +m^2 (3u+s)−su
(m^2 −u)^2
+
2 m^2 (s+u+ 2m^2 )
(m^2 −s)(m^2 −u)
]
+O(α^4 ) (11.50)
whereα= 1/ 137 .036 is the fine-structure constant.
a) Express the Mandelstam variablessanduin terms of the initial
and final photon energiesωandω′.
b) Express the scattering angleθFTbetween the initial and final pho-
ton three-momenta in terms ofωandω′.
c) Express the differential scattering cross sectiondσ/dΩFTin terms
ofωandω′. Show that your result is equivalent to theKlein-Nishina
formula
dσ
dΩFT
=
α^2
2 m^2
ω′^2
ω^2
[ω
ω′
+
ω′
ω
−sin^2 θFT
]
. (11.51)

11.3) Consider the process ofmuon decay,μ−→e−νeνμ. In section 88,
we will compute|T|^2 for this process (summed over the possible spin
states of the decay products, and averaged over the possible spin
states of the initial muon), with the result

|T|^2 = 64G^2 F(k 1 ·k′ 2 )(k 1 ′·k′ 3 ), (11.52)
whereGFis theFermi constant, k 1 is the four-momentum of the
muon, andk′ 1 , 2 , 3 are the four-momenta of theνe,νμ, ande−, respec-
tively. In the rest frame of the muon, its decay rate is therefore
Γ =
32 G^2 F
m
∫
(k 1 ·k′ 2 )(k′ 1 ·k′ 3 )dLIPS 3 (k 1 ), (11.53)
11: Cross Sections and Decay Rates 102

wherek 1 = (m, 0 ), andmis the muon mass. The neutrinos are
massless, and the electron mass is 200 times less than the muon mass,
so we can take the electron to be massless as well. To evaluateΓ, we
perform the following analysis.
a) Show that
Γ =
32 G^2 F
m
∫
̃dk′ 3 k 1 μk 3 ′ν
∫
k′ 2 μk 1 ′νdLIPS 2 (k 1 −k 3 ′). (11.54)
b) Use Lorentz invariance to argue that, form 1 ′=m 2 ′= 0,
∫
k 1 ′μk′ 2 νdLIPS 2 (k) =Ak^2 gμν+Bkμkν, (11.55)
whereAandBare numerical constants.
c) Show that, form 1 ′=m 2 ′= 0,
∫
dLIPS 2 (k) =
1
8 π
. (11.56)
d) By contracting both sides of eq. (11.55) withgμν and withkμkν,
and using eq. (11.56), evaluateAandB.
e) Use the results of parts (b) and (d) in eq. (11.54). Setk 1 = (m, 0 ),
and computedΓ/dEe; hereEe≡E′ 3 is the energy of the electron.
Note that the maximum value ofEeis reached when the electron
is emitted in one direction, and the two neutrinos in the opposite
direction; what is this maximum value?
f) Perform the integral overEeto obtain the muon decay rate Γ.
g) The measured lifetime of the muon is 2. 197 × 10 −^6 s. The muon
mass is 105.66 MeV. Determine the value ofGFin GeV−^2. (Your
answer is too low by about 0.2%, due to loop corrections to thedecay
rate.)
h) Define theenergy spectrum of the electronP(Ee)≡Γ−^1 dΓ/dEe.
Note thatP(Ee)dEeis the probability for the electron to be emit-
ted with energy betweenEeandEe+dEe. Draw a graph ofP(Ee)
vs.Ee/mμ.
11.4) Consider a theory of three real scalar fields (A,B, andC) with

L=−^12 ∂μA∂μA−^12 m^2 AA^2
−^12 ∂μB∂μB−^12 m^2 BB^2
−^12 ∂μC∂μC−^12 m^2 CC^2
+gABC. (11.57)
11: Cross Sections and Decay Rates 103

Write down the tree-level scattering amplitude (given by the sum of
the contributing tree diagrams) for each of the following processes:
AA→AA ,
AA→AB ,
AA→BB ,
AA→BC ,
AB→AB ,
AB→AC. (11.58)
Your answers should take the form
T =g^2
[
cs
m^2 s−s
+
ct
m^2 t−t
+
cu
m^2 u−u
]
, (11.59)
where, in each case, eachciis a positive integer, and eachm^2 i ism^2 A
orm^2 Borm^2 C. Hint:T may be zero for some processes.
12: Dimensional Analysis with ̄h=c= 1 104

12 Dimensional Analysis with ̄h=c= 1(3)
Prerequisite: 3
We have set ̄h=c= 1. This allows us to convert a timeT to a lengthL
viaT=c−^1 L, and a lengthLto an inverse massM−^1 viaL= ̄hc−^1 M−^1.
Thus any quantityAcan be thought of as having units of mass to some
power (positive, negative, or zero) that we will call [A]. For example,

[m] = +1, (12.1)
[xμ] =− 1 , (12.2)
[∂μ] = +1, (12.3)
[ddx] =−d. (12.4)
In the last line, we have generalized our considerations to theories ind
spacetime dimensions.
Let us now consider a scalar field indspacetime dimensions with la-
grangian density

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 −
∑N
n=3
1
n!gnφ
n. (12.5)
The action is
S=

∫
ddxL, (12.6)
and the path integral is

Z(J) =
∫
Dφexp
[
i
∫
ddx(L+Jφ)
]
. (12.7)

From eq. (12.7), we see that the actionSmust be dimensionless, because
it appears as the argument of the exponential function. Therefore

[S] = 0. (12.8)
Combining eqs. (12.4) and (12.8) yields

[L] =d. (12.9)
Then, from eqs. (12.9) and (12.3), and the fact that∂μφ∂μφis a term inL,
we see that we must have

[φ] =^12 (d−2). (12.10)
Then, sincegnφnis also a term inL, we must have

[gn] =d−^12 n(d−2). (12.11)
12: Dimensional Analysis with ̄h=c= 1 105

In particular, for theφ^3 theory we have been working with, we have

[g 3 ] =^12 (6−d). (12.12)
Thus we see that the coupling constant ofφ^3 theory is dimensionless in
d= 6 spacetime dimensions.
Theories with dimensionless couplings tend to be more interesting than
theories with dimensionful couplings. This is because any nontrivial de-
pendence of a scattering amplitude on a coupling must be expressed as a
function of a dimensionless parameter. If the coupling is itself dimension-
ful, this parameter must be the ratio of the coupling to the appropriate
power of either the particle massm(if it isn’t zero) or, in the high-energy
regimes≫m^2 , the Mandelstam variables. Thus the relevant parame-
ter isgs−[g]/^2. If [g] is negative [and it usually is: see eq. (12.11)], then
g s−[g]/^2 blows up at high energies, and the perturbative expansion breaks
down. This behavior is connected to thenonrenormalizabilityof theories
with couplings with negative mass dimension, a subject we will take up in
section 18. It turns out that such theories require an infinite number of
input parameters to make sense; see section 29. In the opposite case, [g]
positive, the theory becomes trivial at high energy, becauseg s−[g]/^2 goes
rapidly to zero.
Thus the case of [g] = 0 is just right: scattering amplitudes can have a
nontrivial dependence ongat all energies.
Therefore, from here on, we will be primarily interested inφ^3 theory in
d= 6 spacetime dimensions, where [g 3 ] = 0.

Problems
12.1) Express ̄hcin GeV fm, where 1 fm = 1 Fermi = 10−^13 cm.

12.2) Express the masses of the proton, neutron, pion, electron, muon, and
tau in GeV.

12.3) The proton is a strongly interacting blob of quarks andgluons. It
has a nonzerocharge radiusrp, given byrp^2 =

∫
d^3 xρ(r)r^2 , whereρ(r)
is the quantum expectation value of the electric charge distribution
inside the proton. Estimate the value ofrp, and then look up its
measured value. How accurate was your estimate?
13: The Lehmann-K ̈all ́en Form of the Exact Propagator 106

13 The Lehmann-K ̈all ́en Form of the Exact Propagator (9)
Propagator
Prerequisite: 9
Before turning to the subject of loop corrections to scattering amplitudes,
it will be helpful to consider what we can learn about the exact propagator
∆(x−y) from general principles. We define the exact propagator via

∆(x−y)≡i〈 0 |Tφ(x)φ(y)| 0 〉. (13.1)
We take the fieldφ(x) to be normalized so that

〈 0 |φ(x)| 0 〉= 0 and 〈k|φ(x)| 0 〉=e−ikx. (13.2)
Indspacetime dimensions, the one-particle state|k〉has the normalization

〈k|k′〉= (2π)d−^12 ω δd−^1 (k−k′), (13.3)
withω= (k^2 +m^2 )^1 /^2. The corresponding completeness statement is
∫
dk ̃|k〉〈k|=I 1 , (13.4)

whereI 1 is the identity operator in the one-particle subspace, and

dk ̃≡ d
d− (^1) k
(2π)d−^12 ω

(13.5)
is the Lorentz invariant phase-space differential. We also define the exact
momentum-space propagator∆ ̃(k^2 ) via

∆(x−y)≡
∫ ddk
(2π)d
eik(x−y)∆ ̃(k^2 ). (13.6)
In free-field theory, the momentum-space propagator is

∆( ̃ k^2 ) =^1
k^2 +m^2 −iǫ
. (13.7)
It has an isolated pole atk^2 =−m^2 with residue one;mis the actual, phys-
ical mass of the particle, the mass that enters into the energy-momentum
relation.
We begin our analysis with eq. (13.1). We takex^0 > y^0 , and insert
a complete set of energy eigenstates between the two fields. Recall from
section 5 that there are three general classes of energy eigenstates:

13: The Lehmann-K ̈all ́en Form of the Exact Propagator 107

The ground state or vacuum| 0 〉, which is a single state with zero
energy and momentum.
The one particle states|k〉, specified by a three-momentumkand
with energyω= (k^2 +m^2 )^1 /^2.
States in the multiparticle continuum |k,n〉, specified by a three-
momentumkand other parameters (such as relative momenta among
the different particles) that we will collectively denote asn. The
energy of one of these states isω= (k^2 +M^2 )^1 /^2 , whereM≥ 2 m;M
is one of the parameters in the setn.
Thus we get

〈 0 |φ(x)φ(y)| 0 〉=〈 0 |φ(x)| 0 〉〈 0 |φ(y)| 0 〉
+
∫
dk ̃〈 0 |φ(x)|k〉〈k|φ(y)| 0 〉
+
∑
n
∫
̃dk〈 0 |φ(x)|k,n〉〈k,n|φ(y)| 0 〉. (13.8)
The sum overnis schematic, and includes integrals over continuous pa-
rameters like relative momenta.
The first two terms in eq. (13.8) can be simplified via eq. (13.2). Also,
writing the field asφ(x) = exp(−iPμxμ)φ(0)exp(+iPμxμ), wherePμis the
energy-momentum operator, gives us

〈k,n|φ(x)| 0 〉=e−ikx〈k,n|φ(0)| 0 〉, (13.9)
wherek^0 = (k^2 +M^2 )^1 /^2. We now have

〈 0 |φ(x)φ(y)| 0 〉=
∫
dke ̃ ik(x−y)+∑
n
∫
dke ̃ ik(x−y)|〈k,n|φ(0)| 0 〉|^2. (13.10)
Next, we define thespectral density

ρ(s)≡
∑
n
|〈k,n|φ(0)| 0 〉|^2 δ(s−M^2 ). (13.11)
Obviously,ρ(s)≥0 fors≥ 4 m^2 , andρ(s) = 0 fors < 4 m^2. Now we have

〈 0 |φ(x)φ(y)| 0 〉=
∫
dke ̃ ik(x−y)+
∫∞
4 m^2
dsρ(s)
∫
dk e ̃ ik(x−y). (13.12)
In the first term,k^0 = (k^2 +m^2 )^1 /^2 , and in the second term,k^0 = (k^2 +s)^1 /^2.
Clearly we can also swapxandyto get

〈 0 |φ(y)φ(x)| 0 〉=
∫
dk e ̃ −ik(x−y)+
∫∞
4 m^2
dsρ(s)
∫
dk e ̃ −ik(x−y) (13.13)
13: The Lehmann-K ̈all ́en Form of the Exact Propagator 108

as well. We can then combine eqs. (13.12) and (13.13) into a formula for
the time-ordered product

〈 0 |Tφ(x)φ(y)| 0 〉=θ(x^0 −y^0 )〈 0 |φ(x)φ(y)| 0 〉+θ(y^0 −x^0 )〈 0 |φ(y)φ(x)| 0 〉,
(13.14)
whereθ(t) is the unit step function, by means of the identity

∫
ddk
(2π)d
eik(x−y)
k^2 +m^2 −iǫ
=iθ(x^0 −y^0 )
∫
dke ̃ ik(x−y)
+iθ(y^0 −x^0 )
∫
dke ̃ −ik(x−y); (13.15)
the derivation of eq. (13.15) was sketched in section 8. Combining eqs. (13.12–
13.15), we get

i〈 0 |Tφ(x)φ(y)| 0 〉=
∫ ddk
(2π)d
eik(x−y)
[
1
k^2 +m^2 −iǫ
+
∫∞
4 m^2
dsρ(s)
1
k^2 +s−iǫ
]
. (13.16)

Comparing eqs. (13.1), (13.6), and (13.16), we see that

∆ ̃(k^2 ) =^1
k^2 +m^2 −iǫ
+
∫∞
4 m^2
dsρ(s)
1
k^2 +s−iǫ
. (13.17)
This is theLehmann-K ̈all ́en formof the exact momentum-space propagator
∆ ̃(k^2 ). We note in particular that∆ ̃(k^2 )has an isolated pole atk^2 =−m^2
with residue one, just like the propagator in free-field theory.

Problems
13.1) Consider an interacting scalar field theory indspacetime dimensions,

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 −L 1 (φ), (13.18)
whereL 1 (φ) is a function ofφ(and not its derivatives). The exact
momentum-space propagator forφcan be expressed in Lehmann-
K ̈all ́en form by eq. (13.17). Find a formula for the renormalizing fac-
torZφin terms ofρ(s). Hint: consider the commutator [φ(x),φ ̇(y)].
14: Loop Corrections to the Propagator 109

14 Loop Corrections to the Propagator (10, 12, 13)
Prerequisite: 10, 12, 13
In section 10, we wrote the exact propagator as

1
i∆(x^1 −x^2 )≡〈^0 |Tφ(x^1 )φ(x^2 )|^0 〉=δ^1 δ^2 iW(J)
∣∣
∣J=0, (14.1)
whereiW(J) is the sum of connected diagrams, andδiacts to remove a
source from a diagram and label the corresponding propagator endpoint
xi. Inφ^3 theory, theO(g^2 ) corrections to^1 i∆(x 1 −x 2 ) come from the di-
agrams of fig. (14.1). To compute them, it is simplest to work directly in
momentum space, following the Feynman rules of section 10. An appro-
priate assignment of momenta to the lines is shown in fig. (14.1); we then
have

1
i∆ ̃(k
(^2) ) = 1
i∆( ̃ k
(^2) ) + 1
i∆( ̃ k
(^2) )
[
iΠ(k^2 )
]
1
i∆( ̃ k
(^2) ) +O(g (^4) ), (14.2)
where
∆( ̃ k^2 ) =^1
k^2 +m^2 −iǫ

(14.3)
is the free-field propagator, and

iΠ(k^2 ) =^12 (ig)^2
(
1
i
) 2 ∫ ddℓ
(2π)d
∆(( ̃ ℓ+k)^2 )∆( ̃ ℓ^2 )
−i(Ak^2 +Bm^2 ) +O(g^4 ) (14.4)
is theself-energy. Here we have written the integral appropriate for d
spacetime dimensions; for now we will leavedarbitrary, but later we will
want to focus ond= 6, where the couplinggis dimensionless.
In the first term in eq. (14.4), the factor of one-half is the symmetry
factor associated with exchanging the top and bottom semicircular prop-
agators. Also, we have written the vertex factor asigrather thaniZgg
because we expectZg= 1 +O(g^2 ), and so theZg−1 contribution can
be lumped into theO(g^4 ) term. In the second term,A =Zφ−1 and
B=Zm−1 are both expected to beO(g^2 ).
It will prove convenient to define Π(k^2 ) to all orders via the geometric
series

1
i∆ ̃(k
(^2) ) = 1
i∆( ̃ k
(^2) ) + 1
i∆( ̃ k
(^2) )
[
iΠ(k^2 )
]
1
i∆( ̃ k
(^2) )
+^1 i∆( ̃ k^2 )
[
iΠ(k^2 )
]
1
i
∆( ̃ k^2 )
[
iΠ(k^2 )
]
1
i
∆( ̃ k^2 )
+.... (14.5)

14: Loop Corrections to the Propagator 110

k k k kk
k+l
l
Figure 14.1: TheO(g^2 ) corrections to the propagator.
Figure 14.2: The geometric series for the exact propagator.
This is illustrated in fig. (14.2). The sum in eq. (14.5) will includeallthe
diagrams that contribute to∆ ̃(k^2 ) if we takeiΠ(k^2 ) to be given by the sum
of all diagrams that areone-particle irreducible, or 1PI for short. A diagram
is 1PI if it is still connected after any one line is cut. The 1PI diagrams
that make anO(g^4 ) contribution toiΠ(k^2 ) are shown in fig. (14.3). When
writing down the value of one of these diagrams, we omit the two external
propagators.
If we sum up the series in eq. (14.5), we get

∆ ̃(k^2 ) =^1
k^2 +m^2 −iǫ−Π(k^2 )
. (14.6)
In section 13, we learned that the exact propagator has a poleatk^2 =−m^2
with residue one. This is consistent with eq. (14.6) if and only if

Π(−m^2 ) = 0, (14.7)
Π′(−m^2 ) = 0, (14.8)
where the prime denotes a derivative with respect tok^2. We will use
eqs. (14.7) and (14.8) to fix the values ofAandB.

Figure 14.3: TheO(g^4 ) contributions toiΠ(k^2 ).
14: Loop Corrections to the Propagator 111

Next we turn to the evaluation of theO(g^2 ) contribution toiΠ(k^2 ) in
eq. (14.4). We have the immediate problem that the integral on the right-
hand side diverges at largeℓford≥4. We faced a similar situation in
section 9 when we evaluated the lowest-order tadpole diagram. There we
introduced anultraviolet cutoffΛ that modified the behavior of∆( ̃ ℓ^2 ) at
largeℓ^2. Here, for now, we will simply restrict our attention tod <4,
where the integral in eq. (14.4) is finite. Later we will see what we can say
about larger values ofd.
We will evaluate the integral in eq. (14.4) with a series of tricks. We
first useFeynman’s formulato combine denominators,

1
A 1 ...An
=
∫
dFn(x 1 A 1 +...+xnAn)−n, (14.9)
where the integration measure over theFeynman parametersxiis

∫
dFn= (n−1)!
∫ 1
0
dx 1 ...dxnδ(x 1 +...+xn−1). (14.10)
This measure is normalized so that
∫
dFn1 = 1. (14.11)

We will prove eq. (14.9) in problem 14.1.
In the case at hand, we have

∆(( ̃ k+ℓ)^2 )∆( ̃ ℓ^2 ) =^1
(ℓ^2 +m^2 )((ℓ+k)^2 +m^2 )
=
∫ 1
0
dx
[
x((ℓ+k)^2 +m^2 ) + (1−x)(ℓ^2 +m^2 )
]− 2
=
∫ 1
0
dx
[
ℓ^2 + 2xℓ·k+xk^2 +m^2
]− 2
=
∫ 1
0
dx
[
(ℓ+xk)^2 +x(1−x)k^2 +m^2
]− 2
=
∫ 1
0
dx
[
q^2 +D
]− 2
, (14.12)
where we have suppressed theiǫ’s for notational convenience; they can be
restored via the replacementm^2 →m^2 −iǫ. In the last line we have defined

q≡ℓ+xk (14.13)
and
D≡x(1−x)k^2 +m^2. (14.14)

14: Loop Corrections to the Propagator 112

Req^0
Im q^0
Figure 14.4: Theq^0 integration contour along the real axis can be rotated
to the imaginary axis without passing through the poles atq^0 =−ω+iǫ
andq^0 = +ω−iǫ.

We then change the integration variable in eq. (14.4) fromℓtoq; the jaco-
bian is trivial, and we haveddℓ=ddq.
Next, think of the integral overq^0 from−∞to +∞as a contour integral
in the complexq^0 plane. If the integrand vanishes fast enough as|q^0 |→∞,
we can rotate this contour clockwise by 90◦, as shown in fig. (14.4), so that
it runs from −i∞to +i∞. In making thisWick rotation, the contour
does not pass over any poles. (Theiǫ’s are needed to make this statement
unambiguous.) Thus the value of the integral is unchanged. It is now
convenient to define a euclideand-dimensional vector ̄qviaq^0 =i ̄qd and
qj= ̄qj; thenq^2 = ̄q^2 , where

q ̄^2 = ̄q^21 +...+ ̄q^2 d. (14.15)
Also,ddq=iddq ̄. Therefore, in general,
∫
ddq f(q^2 −iǫ) =i

∫
ddq f ̄ ( ̄q^2 ) (14.16)
as long asf( ̄q^2 )→0 faster than 1/q ̄das ̄q→∞.
Now we can write
Π(k^2 ) =^12 g^2 I(k^2 )−Ak^2 −Bm^2 +O(g^4 ), (14.17)

where

I(k^2 )≡
∫ 1
0
dx
∫ ddq ̄
(2π)d
1
( ̄q^2 +D)^2
. (14.18)
It is now straightforward to evaluate thed-dimensional integral over ̄qin
spherical coordinates.
Before we perform this calculation, however, let us introduce another
trick, one that can simplify the task of fixingAandBthrough the impo-
sition of eqs. (14.7) and (14.8). Here is the trick: differentiate Π(k^2 ) twice
with respect tok^2 to get

Π′′(k^2 ) =^12 g^2 I′′(k^2 ) +O(g^4 ), (14.19)
14: Loop Corrections to the Propagator 113

where, from eqs. (14.18) and (14.14),

I′′(k^2 ) =
∫ 1
0
dx 6 x^2 (1−x)^2
∫ ddq ̄
(2π)d
1
( ̄q^2 +D)^4
. (14.20)
Then, after we evaluate these integrals, we can get Π(k^2 ) by integrating with
respect tok^2 , subject to the boundary conditions of eqs. (14.7) and (14.8).
In this way we can construct Π(k^2 ) without ever explicitly computingA
andB.
Notice that this trick does something else for us as well. Theintegral
over ̄qin eq. (14.20) is finite for anyd <8, whereas the original integral in
eq. (14.18) is finite only ford <4. This expanded range ofdnow includes
the value of greatest interest,d= 6.
How did this happen? We can gain some insight by making a Taylor
expansion of Π(k^2 ) aboutk^2 =−m^2 :

Π(k^2 ) =
[
1
2 g
(^2) I(−m (^2) ) + (A−B)m 2
]

+
[
1
2 g
(^2) I′(−m (^2) ) +A
]
(k^2 +m^2 )
+2!^1
[
1
2 g
(^2) I′′(−m (^2) )
]
(k^2 +m^2 )^2 +...
+O(g^4 ). (14.21)
From eqs. (14.18) and (14.14), it is straightforward to see thatI(−m^2 )
is divergent ford≥4, I′(−m^2 ) is divergent ford≥6, and, in general,
I(n)(−m^2 ) is divergent ford≥4 + 2n. We can use the O(g^2 ) terms in
AandBto cancel off the^12 g^2 I(−m^2 ) and^12 g^2 I′(−m^2 ) terms in Π(k^2 ),
whether or not they are divergent. But if we are to end up with afinite
Π(k^2 ), all of the remaining terms must be finite, since we have no more free
parameters left to adjust. This is the case ford <8.
Of course, for 4≤d <8, the values ofAandB (and hence the la-
grangian coefficientsZ= 1 +AandZm= 1 +B) are formally infinite, and
this may be disturbing. However, these coefficients are not directly mea-
surable, and so need not obey our preconceptions about theirmagnitudes.
Also, it is important to remember thatAandBeach includes a factor of
g^2 ; this means that we can expand in powers ofAandB as part of our
general expansion in powers ofg. When we compute Π(k^2 ) (which enters
into observable cross sections), all the formally infinite numbers cancel in
a well-defined way, providedd <8.
Ford≥8, this procedure breaks down, and we do not obtain a finite
expression for Π(k^2 ). In this case, we say that the theory isnonrenormaliz-
able. We will discuss the criteria for renormalizability of a theory in detail
in section 18. It turns out thatφ^3 theory is renormalizable ford≤6. (The

14: Loop Corrections to the Propagator 114

problem with 6< d <8 arises from higher-order corrections, as we will see
in section 18.)
Now let us return to the calculation of Π(k^2 ). Rather than using the
trick of first computing Π′′(k^2 ), we will instead evaluate Π(k^2 ) directly
from eq. (14.18) as a function ofdford <4. Then we will analytically
continue the result to arbitraryd. This procedure is known asdimensional
regularization. Then we will fixAandBby imposing eqs. (14.7) and (14.8),
and finally take the limitd→6.
We could just as well use the method of section 9. Making the replace-
ment

∆( ̃ p^2 )→^1
p^2 +m^2 −iǫ
Λ^2
p^2 + Λ^2 −iǫ
, (14.22)
where Λ is the ultraviolet cutoff, renders theO(g^2 ) term in Π(k^2 ) finite
ford <8; This procedure is known asPauli–Villars regularization. We
then evaluate Π(k^2 ) as a function of Λ, fixAandBby imposing eqs. (14.7)
and (14.8), and take the Λ→ ∞limit. Calculations with Pauli-Villars
regularization are generally much more cumbersome than they are with
dimensional regularization. However, the final result for Π(k^2 ) is the same.
Eq. (14.21) demonstrates thatanyregularization scheme will give the same
result ford <8, at least as long as it preserves the Lorentz invariance of
the integrals.
We therefore turn to the evaluation ofI(k^2 ), eq. (14.18). The angu-
lar part of the integral over ̄qyields the area Ωdof the unit sphere ind
dimensions, which is

Ωd=
2 πd/^2
Γ(^12 d)
; (14.23)
this is most easily verified by computing the gaussian integral

∫
ddq e ̄ −q ̄
2
in
both cartesian and spherical coordinates. Here Γ(x) is the Euler gamma
function; for a nonnegative integernand smallx,

Γ(n+1) =n!, (14.24)
Γ(n+^12 ) =
(2n)!
n!2n
√
π , (14.25)
Γ(−n+x) =
(−1)n
n!
[
1
x
−γ+
∑n
k=1k
− (^1) +O(x)
]
, (14.26)
whereγ= 0. 5772 ...is the Euler-Mascheroni constant.
The radial part of the ̄qintegral can also be evaluated in terms of gamma
functions. The overall result (generalized slightly) is
∫ ddq ̄
(2π)d
( ̄q^2 )a
( ̄q^2 +D)b

=
Γ(b−a−^12 d)Γ(a+^12 d)
(4π)d/^2 Γ(b)Γ(^12 d)
D−(b−a−d/2). (14.27)
14: Loop Corrections to the Propagator 115

We will make frequent use of this formula throughout this book. In the
case of interest, eq. (14.18), we havea= 0 andb= 2.
There is one more complication to deal with. Recall that we want to
focus ond= 6 because in that casegis dimensionless. However, for general
d,ghas mass dimensionε/2, where

ε≡ 6 −d. (14.28)
To account for this, we introduce a new parameter ̃μwith dimensions of
mass, and make the replacement

g→gμ ̃ε/^2. (14.29)
In this waygremains dimensionless for allε. Of course, ̃μis not an actual
parameter of thed= 6 theory. Therefore, nothing measurable (like a cross
section) can depend on it.
This seemingly innocuous statement is actually quite powerful, and will
eventually serve as the foundation of the renormalization group.
We now return to eq. (14.18), use eq. (14.26), and setd= 6−ε; we get

I(k^2 ) =
Γ(−1+ε 2 )
(4π)^3
∫ 1
0
dxD
(
4 π
D
)ε/ 2
. (14.30)

Hence, with the substitution of eq. (14.29), and defining

α≡
g^2
(4π)^3
(14.31)
for notational convenience, we have

Π(k^2 ) =^12 αΓ(−1+ε 2 )
∫ 1
0
dxD
(
4 πμ ̃^2
D
)ε/ 2
−Ak^2 −Bm^2 +O(α^2 ). (14.32)
Now we can take theε→0 limit, using eq. (14.26) and

Aε/^2 = 1 +ε 2 lnA+O(ε^2 ). (14.33)
The result is

Π(k^2 ) =−^12 α
[(
2
ε+ 1
)(
1
6 k
(^2) +m 2 )+
∫ 1
0
dxDln
(
4 πμ ̃^2
eγD
)]
−Ak^2 −Bm^2 +O(α^2 ). (14.34)

14: Loop Corrections to the Propagator 116

Here we have used

∫ 1
0 dxD=
1
6 k
(^2) +m (^2). It is now convenient to define
μ≡

√
4 π e−γ/^2 ̃μ , (14.35)
and rearrange things to get

Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/m^2 )
−
{
1
6 α
[
1
ε+ ln(μ/m) +
1
2
]
+A
}
k^2
−
{
α
[
1
ε+ ln(μ/m) +
1
2
]
+B
}
m^2 +O(α^2 ). (14.36)
If we takeAandBto have the form

A=−^16 α
[
1
ε+ ln(μ/m) +
1
2 +κA
]
+O(α^2 ), (14.37)
B=− α
[
1
ε+ ln(μ/m) +
1
2 +κB
]
+O(α^2 ), (14.38)
whereκAandκBare purely numerical constants, then we get

Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/m^2 ) +α
(
1
6 κAk
(^2) +κ
Bm
2 )+O(α (^2) ). (14.39)
Thus this choice ofAandBrenders Π(k^2 ) finite and independent ofμ, as
required.
To fixκAandκB, we must still impose the conditions Π(−m^2 ) = 0 and
Π′(−m^2 ) = 0. The easiest way to do this is to first note that, schematically,
Π(k^2 ) =^12 α
∫ 1
0
dxDlnD+ linear ink^2 andm^2 +O(α^2 ). (14.40)
We can then impose Π(−m^2 ) = 0 via
Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/D 0 ) + linear in (k^2 +m^2 ) +O(α^2 ). (14.41)
where
D 0 ≡D
∣∣
∣
k^2 =−m^2
= [1−x(1−x)]m^2. (14.42)
Now it is straightforward to differentiate eq. (14.41) with respect tok^2 , and
find that Π′(−m^2 ) vanishes for
Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/D 0 )− 121 α(k^2 +m^2 ) +O(α^2 ). (14.43)
The integral overxcan be done in closed form; the result is
Π(k^2 ) = 121 α
[
c 1 k^2 +c 2 m^2 + 2k^2 f(r)
]
+O(α^2 ), (14.44)

14: Loop Corrections to the Propagator 117

-30 -20 -10 10 20 30
k^2
m^2
-0.2
-0.1
0.1
Α
Figure 14.5: The real and imaginary parts of Π(k^2 )/(k^2 +m^2 ) in units of
α.

wherec 1 = 3−π

√
3,c 2 = 3− 2 π
√
3, and
f(r) =r^3 tanh−^1 (1/r), (14.45)
r= (1 + 4m^2 /k^2 )^1 /^2. (14.46)
There is a branch point atk^2 =− 4 m^2 , and Π(k^2 ) acquires an imaginary
part fork^2 <− 4 m^2 ; we will discuss this further in the next section.
We can write the exact propagator as

∆ ̃(k^2 ) =
( 1
1 −Π(k^2 )/(k^2 +m^2 )
) 1
k^2 +m^2 −iǫ
. (14.47)
In fig. (14.5), we plot the real and imaginary parts of Π(k^2 )/(k^2 +m^2 ) in
units ofα. We see that its values are quite modest for the plotted range.
For much larger values of|k^2 |, we have

Π(k^2 )
k^2 +m^2
≃ 121 α
[
ln(k^2 /m^2 ) +c 1
]
+O(α^2 ). (14.48)
If we had kept track of theiǫ’s,k^2 would bek^2 −iǫ; whenk^2 is negative,
we have ln(k^2 −iǫ) = ln|k^2 |−iπ. The imaginary part of Π(k^2 )/(k^2 +m^2 )
therefore approaches the asymptotic value of− 121 πα+O(α^2 ) whenk^2 is
large and negative. The real part of Π(k^2 )/(k^2 +m^2 ), however, continues
to increase logarithmically with|k^2 |when|k^2 |is large. We will begin to
address the meaning of this in section 26.

14: Loop Corrections to the Propagator 118

Problems
14.1) Derive a generalization of Feynman’s formula,

1
Aα 11 ...Aαnn
=
Γ(
∑
∏ iαi)
iΓ(αi)
1
(n−1)!
∫
dFn
∏
ix
αi− 1
i
(
∑
ixiAi)
∑
iαi
. (14.49)
Hint: start with
Γ(α)
Aα
=
∫∞
0
dt tα−^1 e−At, (14.50)
which defines the gamma function. Put an index onA,α, andt, and
take the product. Then multiply on the right-hand side by
1 =
∫∞
0
dsδ(s−
∑
iti). (14.51)
Make the change of variableti=sxi, and carry out the integral over
s.
14.2) Verify eq. (14.23).

14.3) a) Show that
∫
ddq qμf(q^2 ) = 0, (14.52)
∫
ddq qμqνf(q^2 ) =C 2 gμν

∫
ddq q^2 f(q^2 ), (14.53)
and evaluate the constantC 2 in terms ofd. Hint: use Lorentz symme-
try to argue for the general structure, and evaluateC 2 by contracting
withgμν.
b) Similarly evaluate
∫
ddq qμqνqρqσf(q^2 ).
14.4) Compute the values ofκAandκB.

14.5) Compute theO(λ) correction to the propagator inφ^4 theory (see
problem 9.2) ind= 4−εspacetime dimensions, and compute the
O(λ) terms inAandB.

14.6) Repeat problem 14.5 for the theory of problem 9.3.

14.7)Renormalization of the anharmonic oscillator. Consider an anhar-
monic oscillator, specified by the lagrangian

L=^12 Zq ̇^2 −^12 Zωω^2 q^2 −Zλλω^3 q^4. (14.54)
We set ̄h= 1 andm= 1;λis then dimensionless.
14: Loop Corrections to the Propagator 119

a) Find the hamiltonianH corresponding toL. Write it asH =
H 0 +H 1 , whereH 0 =^12 P^2 +^12 ω^2 Q^2 , and [Q,P] =i.
b) Let| 0 〉and| 1 〉be the ground and first excited states ofH 0 , and
let |Ω〉and|I〉be the ground and first excited states ofH. (We
take all these eigenstates to have unit norm.) We defineωto be the
excitation energy ofH,ω≡EI−EΩ. We normalize the position
operator Qby setting〈I|Q|Ω〉 =〈 1 |Q| 0 〉 = (2ω)−^1 /^2. Finally, to
make things mathematically simpler, we setZλequal to one, rather
than using a more physically motivated definition. WriteZ= 1 +A
andZω= 1 +B, whereA=κAλ+O(λ^2 ) andB=κBλ+O(λ^2 ).
Use Rayleigh–Schr ̈odinger perturbation theory to computetheO(λ)
corrections to the unperturbed energy eigenvalues and eigenstates.
c) Find the numerical values ofκAandκB that yieldω=EI−EΩ
and〈I|Q|Ω〉= (2ω)−^1 /^2.
d) Now think of the lagrangian of eq. (14.54) as specifying a quantum
field theory ind= 1 dimensions. Compute theO(λ) correction to
the propagator. FixκAandκBby requiring the propagator to have a
pole atk^2 =−ω^2 with residue one. Do your results agree with those
of part (c)? Should they?
15: The One-Loop Correction in Lehmann-K ̈all ́en Form 120

15 The One-Loop Correction in Lehmann-K ̈all ́en Form (14)
Lehmann-K ̈all ́en Form
Prerequisite: 14
In section 13, we found that the exact propagator could be written in
Lehmann-K ̈all ́en form as

∆ ̃(k^2 ) =^1
k^2 +m^2 −iǫ
+
∫∞
4 m^2
dsρ(s)
1
k^2 +s−iǫ
, (15.1)
where thespectral densityρ(s) is real and nonnegative. In section 14, on
the other hand, we found that the exact propagator could be written as

∆ ̃(k^2 ) =^1
k^2 +m^2 −iǫ−Π(k^2 )
, (15.2)
and that, toO(g^2 ) inφ^3 theory in six dimensions,

Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/D 0 )− 121 α(k^2 +m^2 ) +O(α^2 ), (15.3)
where
α≡g^2 /(4π)^3 , (15.4)
D=x(1−x)k^2 +m^2 −iǫ , (15.5)
D 0 = [1−x(1−x)]m^2. (15.6)

In this section, we will attempt to reconcile eqs. (15.2) and(15.3) with
eq. (15.1).
Let us begin by considering the imaginary part of the propagator. We
will always takek^2 andm^2 to be real, and explicitly include the appropriate
factors ofiǫwhenever they are needed.
We can use eq. (15.1) and the identity

1
x−iǫ
=
x
x^2 +ǫ^2
+
iǫ
x^2 +ǫ^2
=P
1
x
+iπδ(x), (15.7)
wherePmeans the principal part, to write

Im∆ ̃(k^2 ) =πδ(k^2 +m^2 ) +
∫∞
4 m^2
dsρ(s)πδ(k^2 +s)
=πδ(k^2 +m^2 ) +πρ(−k^2 ), (15.8)
15: The One-Loop Correction in Lehmann-K ̈all ́en Form 121

whereρ(s)≡0 fors < 4 m^2. Thus we have

πρ(s) = Im∆ ̃(−s) for s≥ 4 m^2. (15.9)
Let us now suppose that Im Π(k^2 ) = 0 for some range ofk^2. (In section
14, we saw that theO(α) contribution to Π(k^2 ) is purely real fork^2 >
− 4 m^2 .) Then, from eqs. (15.2) and (15.7), we get

Im∆ ̃(k^2 ) =πδ(k^2 +m^2 −Π(k^2 )) for Im Π(k^2 ) = 0. (15.10)
From Π(−m^2 ) = 0, we know that the argument of the delta function van-
ishes atk^2 =−m^2 , and from Π′(−m^2 ) = 0, we know that the derivative of
this argument with respect tok^2 equals one atk^2 =−m^2. Therefore

Im∆ ̃(k^2 ) =πδ(k^2 +m^2 ) for Im Π(k^2 ) = 0. (15.11)
Comparing this with eq. (15.8), we see thatρ(−k^2 ) = 0 if Im Π(k^2 ) = 0.
Now suppose Im Π(k^2 ) isnotzero for some range ofk^2. (In section 14,
we saw that theO(α) contribution to Π(k^2 ) has a nonzero imaginary part
fork^2 <− 4 m^2 .) Then we can ignore theiǫin eq. (15.2), and

Im∆ ̃(k^2 ) =
Im Π(k^2 )
(k^2 +m^2 + Re Π(k^2 ))^2 + (Im Π(k^2 ))^2
for Im Π(k^2 ) 6 = 0.
(15.12)
Comparing this with eq. (15.8) we see that

πρ(s) =
Im Π(−s)
(−s+m^2 + Re Π(−s))^2 + (Im Π(−s))^2
. (15.13)
Since we knowρ(s) = 0 fors < 4 m^2 , this tells us that we must also have
Im Π(−s) = 0 fors < 4 m^2 , or equivalently Im Π(k^2 ) = 0 fork^2 >− 4 m^2.
This is just what we found for theO(α) contribution to Π(k^2 ) in section

We can also see this directly from eq. (15.3), without doing the integral
overx. The integrand in this formula is real as long as the argumentof the
logarithm is real and positive. From eq. (15.5), we see thatDis real and
positive if and only ifx(1−x)k^2 >−m^2. The maximum value ofx(1−x)
is 1/4, and so the argument of the logarithm is real and positive for the
whole integration range 0≤x≤1 if and only if k^2 >− 4 m^2. In this
regime, Im Π(k^2 ) = 0. On the other hand, fork^2 <− 4 m^2 , the argument
of the logarithm becomes negative for some of the integration range, and
so Im Π(k^2 ) 6 = 0 fork^2 <− 4 m^2. This is exactly what we need to reconcile
eqs. (15.2) and (15.3) with eq. (15.1).

Problems
15: The One-Loop Correction in Lehmann-K ̈all ́en Form 122

15.1) In this problem we will verify the result of problem 13.1 toO(α).

a) Let Πloop(k^2 ) be given by the first line of eq. (14.32), withε >0.
Show that, up toO(α^2 ) corrections,
A= Π′loop(−m^2 ). (15.14)
Then use Cauchy’s integral formula to write this as
A=
∮
dw
2 πi
Πloop(w)
(w+m^2 )^2
, (15.15)
where the contour of integration is a small counterclockwise circle
around−m^2 in the complexwplane.
b) By examining eq. (14.32), show that the only singularity of Πloop(k^2 )
is a branch point atk^2 =− 4 m^2. Take the cut to run along the neg-
ative real axis.
c) Distort the contour in eq. (15.15) to a circle at infinity with a detour
around the branch cut. Examine eq. (14.32) to show that, forε >0,
the circle at infinity does not contribute. The contour around the
branch cut then yields
A=
∫− 4 m 2
−∞
dw
2 πi
1
(w+m^2 )^2
[
Πloop(w+iǫ)−Πloop(w−iǫ)
]
, (15.16)
whereǫis infinitesimal (and is not to be confused withε= 6−d).
d) Examine eq. (14.32) to show that the real part of Πloop(w) is con-
tinuous across the branch cut, and that the imaginary part changes
sign, so that
Πloop(w+iǫ)−Πloop(w−iǫ) =− 2 iIm Πloop(w−iǫ). (15.17)
e) Letw=−sin eq. (15.16) and use eq. (15.17) to get
A=−
1
π
∫∞
4 m^2
ds
Im Πloop(−s−iǫ)
(s−m^2 )^2
. (15.18)
Use this to verify the result of problem 13.1 toO(α).
15.2)Dispersion relations. Consider the exact Π(k^2 ), withε= 0. Assume
that its only singularity is a branch point atk^2 =− 4 m^2 , that it obeys
eq. (15.17), and that Π(k^2 ) grows more slowly than|k^2 |^2 at large|k^2 |.
By recapitulating the analysis in the previous problem, show that

Π′′(k^2 ) =
2
π
∫∞
4 m^2
ds
Im Π(−s−iε)
(k^2 +s)^3
. (15.19)
15: The One-Loop Correction in Lehmann-K ̈all ́en Form 123

This is atwice subtracted dispersion relation. It gives Π′′(k^2 ) through-
out the complexk^2 plane in terms of the values of the imaginary part
of Π(k^2 ) along the branch cut.
16: Loop Corrections to the Vertex 124

16 Loop Corrections to the Vertex (14)
Prerequisite: 14
Consider theO(g^3 ) diagram of fig. (16.1), which corrects theφ^3 vertex. In
this section we will evaluate this diagram.
We can define an exact three-point vertex functioniV 3 (k 1 ,k 2 ,k 3 ) as the
sum of one-particle irreducible diagrams with three external lines carrying
momentak 1 ,k 2 , andk 3 , all incoming, withk 1 +k 2 +k 3 = 0 by momentum
conservation. (In adopting this convention, we allowki^0 to have either sign;
ifkiis the momentum of an external particle, then the sign ofk^0 iis positive
if the particle is incoming, and negative if it is outgoing.) The original
vertexiZggis the first term in this sum, and the diagram of fig. (16.1) is
the second. Thus we have

iV 3 (k 1 ,k 2 ,k 3 ) =iZgg+ (ig)^3
(
1
i
) 3 ∫ ddℓ
(2π)d
∆(( ̃ ℓ−k 1 )^2 )∆(( ̃ ℓ+k 2 )^2 )∆( ̃ ℓ^2 )
+O(g^5 ). (16.1)
In the second term, we have setZg= 1 +O(g^2 ). We proceed immediately
to the evaluation of this integral, using the series of tricks from section 14.
First we use Feynman’s formula to write

∆(( ̃ ℓ−k 1 )^2 )∆(( ̃ ℓ+k 2 )^2 )∆( ̃ ℓ^2 )
=
∫
dF 3
[
x 1 (ℓ−k 1 )^2 +x 2 (ℓ+k 2 )^2 +x 3 ℓ^2 +m^2
]− 3
, (16.2)
where ∫

dF 3 = 2
∫ 1
0
dx 1 dx 2 dx 3 δ(x 1 +x 2 +x 3 −1). (16.3)
We manipulate the right-hand side of eq. (16.2) to get

∆(( ̃ ℓ−k 1 )^2 )∆(( ̃ ℓ+k 2 )^2 )∆( ̃ ℓ^2 )
=
∫
dF 3
[
ℓ^2 − 2 ℓ·(x 1 k 1 −x 2 k 2 ) +x 1 k^21 +x 2 k^22 +m^2
]− 3
=
∫
dF 3
[
(ℓ−x 1 k 1 +x 2 k 2 )^2 +x 1 (1−x 1 )k^21 +x 2 (1−x 2 )k^22
+ 2x 1 x 2 k 1 ·k 2 +m^2
]− 3
=
∫
dF 3
[
q^2 +D
]− 3
. (16.4)

In the last line, we have definedq≡ℓ−x 1 k 1 +x 2 k 2 , and

D≡x 1 (1−x 1 )k^21 +x 2 (1−x 2 )k^22 + 2x 1 x 2 k 1 ·k 2 +m^2
=x 3 x 1 k^21 +x 3 x 2 k 22 +x 1 x 2 k 32 +m^2 , (16.5)
16: Loop Corrections to the Vertex 125

k 1
k 3 k 2
(^) l + k 2
l k l 1
Figure 16.1: TheO(g^3 ) correction to the vertexiV 3 (k 1 ,k 2 ,k 3 ).
where we usedk^23 = (k 1 +k 2 )^2 andx 1 +x 2 +x 3 = 1 to simplify the second
line.
After making a Wick rotation of theq^0 contour, we have
V 3 (k 1 ,k 2 ,k 3 )/g=Zg+g^2
∫
dF 3
∫ dd ̄q
(2π)d

1
( ̄q^2 +D)^3
+O(g^4 ), (16.6)
where ̄qis a euclidean vector. This integral diverges ford≥6. We therefore
evaluate it ford <6, using the general formula from section 14; the result
is ∫
ddq ̄
(2π)d

1
( ̄q^2 +D)^3
=
Γ(3−^12 d)
2(4π)d/^2
D−(3−d/2). (16.7)
Now we setd= 6−ε. To keepgdimensionless, we make the replacement
g→gμ ̃ε/^2. Then we have

V 3 (k 1 ,k 2 ,k 3 )/g=Zg+^12 αΓ(ε 2 )
∫
dF 3
(
4 πμ ̃^2
D
)ε/ 2
+O(α^2 ), (16.8)
whereα=g^2 /(4π)^3. Now we can take theε→0 limit. The result is

V 3 (k 1 ,k 2 ,k 3 )/g=Zg+^12 α
[
2
ε
+
∫
dF 3 ln
(
4 π ̃μ^2
eγD
)]
+O(α^2 ), (16.9)
where we have used

∫
dF 3 = 1. We now letμ^2 = 4πe−γ ̃μ^2 , set
Zg= 1 +C , (16.10)
and rearrange to get

V 3 (k 1 ,k 2 ,k 3 )/g= 1 +
{
α
[
1
ε+ ln(μ/m)
]
+C
}
−^12 α
∫
dF 3 ln(D/m^2 )
+O(α^2 ). (16.11)
16: Loop Corrections to the Vertex 126

If we takeCto have the form

C=−α
[
1
ε+ ln(μ/m) +κC
]
+O(α^2 ), (16.12)
whereκCis a purely numerical constant, we get

V 3 (k 1 ,k 2 ,k 3 )/g= 1−^12 α
∫
dF 3 ln(D/m^2 )−κCα+O(α^2 ). (16.13)
Thus this choice ofCrendersV 3 (k 1 ,k 2 ,k 3 ) finite and independent ofμ, as
required.
We now need a condition, analogous to Π(−m^2 ) = 0 and Π′(−m^2 ) = 0,
to fix the value ofκC. These conditions on Π(k^2 ) were mandated by known
properties of the exact propagator, but there is nothing directly comparable
for the vertex. Different choices ofκCcorrespond to different definitions of
the couplingg. This is because, in order to measureg, we would measure
a cross section that depends ong; these cross sections also depend onκC.
Thus we can use any value forκC that we might fancy, as long as we all
agree on that value when we compare our calculations with experimental
measurements. It is then most convenient to simply setκC = 0. This
corresponds to the condition

V 3 (0, 0 ,0) =g. (16.14)
This condition can then also be used to fix the higher-order (ing) terms in
Zg.
The integrals over the Feynman parameters in eq. (16.13) cannot be
done in closed form, but it is easy to see that if (for example)|k^21 | ≫m^2 ,
then

V 3 (k 1 ,k 2 ,k 3 )/g≃ 1 −^12 α
[
ln(k^21 /m^2 ) +O(1)
]
+O(α^2 ). (16.15)
Thus the magnitude of the one-loop correction to the vertex function in-
creases logarithmically with|k^2 i|when|k^2 i|≫m^2. This is the same behavior
that we found for Π(k^2 )/(k^2 +m^2 ) in section 14.

Problems
16.1) Compute theO(λ^2 ) correction toV 4 inφ^4 theory (see problem 9.2) in
d= 4−εspacetime dimensions. TakeV 4 =λwhen all four external
momenta are on shell, ands= 4m^2. What is theO(λ) contribution
toC?

16.2) Repeat problem 16.1 for the theory of problem 9.3.

17: Other 1PI Vertices 127

17 Other 1PI Vertices (16)
Prerequisite: 16
In section 16, we defined the three-point vertex functioniV 3 (k 1 ,k 2 ,k 3 ) as
the sum of all one-particle irreducible diagrams with threeexternal lines,
with the external propagators removed. We can extend this definition to
then-point vertexiVn(k 1 ,...,kn).
There are two key differences betweenVn> 3 andV 3 inφ^3 theory. The
first is that there is no tree-level contribution toVn> 3. The second is that
the one-loop contribution toVn> 3 is finite ford < 2 n. In particular, the
one-loop contribution toVn> 3 is finite ford= 6.
Let us see how this works for the casen= 4. We treat all the external
momenta as incoming, so thatk 1 +k 2 +k 3 +k 4 = 0. One of the three
contributing one-loop diagrams is shown in fig. (17.1); in this diagram, the
k 3 vertex is opposite to thek 1 vertex. Two other inequivalent diagrams are
then obtained by swappingk 3 ↔k 2 andk 3 ↔k 4. We then have

iV 4 =g^4
∫
d^6 ℓ
(2π)^6
∆(( ̃ ℓ−k 1 )^2 )∆(( ̃ ℓ+k 2 )^2 )∆(( ̃ ℓ+k 2 +k 3 )^2 )∆( ̃ ℓ^2 )
+ (k 3 ↔k 2 ) + (k 3 ↔k 4 )
+O(g^6 ). (17.1)
Feynman’s formula gives

∆(( ̃ ℓ−k 1 )^2 )∆(( ̃ ℓ+k 2 )^2 )∆(( ̃ ℓ+k 2 +k 3 )^2 )∆( ̃ ℓ^2 )
=
∫
dF 4
[
x 1 (ℓ−k 1 )^2 +x 2 (ℓ+k 2 )^2 +x 3 (ℓ+k 2 +k 3 )^2 +x 4 ℓ^2 +m^2
]− 4
=
∫
dF 4
[
q^2 +D 1234
]− 4
, (17.2)
whereq=ℓ−x 1 k 1 +x 2 k 2 +x 3 (k 2 +k 3 ) and, after making repeated use of
x 1 +x 2 +x 3 +x 4 = 1 andk 1 +k 2 +k 3 +k 4 = 0,

D 1234 =x 1 x 4 k^21 +x 2 x 4 k^22 +x 2 x 3 k^23 +x 1 x 3 k^24
+x 1 x 2 (k 1 +k 2 )^2 +x 3 x 4 (k 2 +k 3 )^2 +m^2. (17.3)
We see that the integral overqis finite ford <8, and in particular for
d= 6. After a Wick rotation of theq^0 contour and applying the general
formula of section 14, we find

∫
d^6 q
(2π)^6
1
(q^2 +D)^4
=
i
6(4π)^3 D
. (17.4)
17: Other 1PI Vertices 128

k 1
k 2
k 4
k (^2) k 3
k 2 k 3
k 1
l +

l
l + l
Figure 17.1: One of the three one-loop Feynman diagrams contributing
to the four-point vertexiV 4 (k 1 ,k 2 ,k 3 ,k 4 ); the other two are obtained by
swappingk 3 ↔k 2 andk 3 ↔k 4.
Thus we get

V 4 =
g^4
6(4π)^3
∫
dF 4
( 1
D 1234
+
1
D 1324
+
1
D 1243
)
+O(g^6 ). (17.5)
This expression is finite and well-defined; the same is true for the one-loop
contribution toVnfor alln >3.

Problems
17.1) Verify eq. (17.3).

18: Higher-Order Corrections and Renormalizability 129

18 Higher-Order Corrections and Renormalizability (17)
Renormalizability
Prerequisite: 17
In sections 14–17, we computed the one-loop diagrams with two, three, and
four external lines forφ^3 theory in six dimensions. We found that the first
two involved divergent momentum integrals, but that these divergences
could be absorbed into the coefficients of terms in the lagrangian. If this is
true for all higher-order (ing) contributions to the propagator and to the
one-particle irreducible vertex functions (withn≥3 external lines), then
we say that the theory isrenormalizable. If this is not the case, and further
divergences arise, it may be possible to absorb them by adding some new
terms to the lagrangian. If a finite number of such new terms isrequired,
the theory is still said to be renormalizable. However, if aninfinite number
of new terms is required, then the theory is said to benonrenormalizable.
Despite the infinite number of parameters needed to specify it, a nonrenor-
malizable theory is generally able to make useful predictions at energies
below someultraviolet cutoff Λ; we will discuss this in section 29.
In this section, we will deduce the necessary conditions forrenormaliz-
ability. As an example, we will analyze a scalar field theory indspacetime
dimensions of the form

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 −
∑∞
n=3
1
n!Zngnφ
n. (18.1)
Consider a Feynman diagram withEexternal lines,Iinternal lines,L
closed loops, andVnvertices that connectnlines. (HereVnis just a num-
ber, not to be confused with the vertex functionVn.) Do the momentum
integrals associated with this diagram diverge?
We begin by noting that each closed loop gives a factor ofddℓi, and each
internal propagator gives a factor of 1/(p^2 +m^2 ), wherepis some linear
combination of external momentakiand loop momentaℓi. The diagram
would then appear to have an ultraviolet divergence at largeℓiif there are
moreℓ’s in the numerator than there are in the denominator. The number
ofℓ’s in the numerator minus the number ofℓ’s in the denominator is the
diagram’ssuperficial degree of divergence

D≡dL− 2 I , (18.2)
and the diagram appears to be divergent if

D≥ 0. (18.3)
18: Higher-Order Corrections and Renormalizability 130

Next we derive a more useful formula forD. The diagram hasEexternal
lines, so another contributing diagram is the tree diagram where all the lines
are joined by a single vertex, with vertex factor−iZEgE; this is, in fact,
the value of this entire diagram, which then has mass dimension [gE]. (The
Z’s are all dimensionless, by definition.) Therefore, the original diagram
also has mass dimension [gE], since both are contributions to the same
scattering amplitude:
[diagram] = [gE]. (18.4)

On the other hand, the mass dimension of any diagram is given by the sum
of the mass dimensions of its components, namely

[diagram] =dL− 2 I+
∑∞
n=3
Vn[gn]. (18.5)
From eqs. (18.2), (18.4), and (18.5), we get

D= [gE]−
∑∞
n=3
Vn[gn]. (18.6)
This is the formula we need.
From eq. (18.6), it is immediately clear that if any [gn]<0, we expect
uncontrollable divergences, sinceDincreases with every added vertex of
this type. Therefore,a theory with any[gn]< 0 is nonrenormalizable.
According to our results in section 12, the coupling constants have mass
dimension
[gn] =d−^12 n(d−2), (18.7)

and so we have

[gn]<0 if n >
2 d
d− 2
. (18.8)
Thus we are limited to powers no higher thanφ^4 in four dimensions, and
no higher thanφ^3 in six dimensions.
The same criterion applies to more complicated theories as well:a the-
ory is nonrenormalizable if any coefficient of any term in the lagrangian
has negative mass dimension.
What about theories with couplings with only positive or zero mass
dimension? We see from eq. (18.6) that the only dangerous diagrams (those
withD≥0) are those for which [gE]≥0. But in this case, we can absorb
the divergence simply by adjusting the value ofZE. This discussion also
applies to the propagator; we can think of Π(k^2 ) as representing the loop-
corrected counterterm vertexAk^2 +Bm^2 , with AandBm^2 playing the
roles of two couplings. We have [A] = 0 and [Bm^2 ] = 2, so the contributing

18: Higher-Order Corrections and Renormalizability 131

Figure 18.1: The one-loop contribution toV 4.
Figure 18.2: A two-loop contribution toV 4 , and the corresponding coun-
terterm insertion.

diagrams are expected to be divergent (as we have already seen in detail),
and the divergences must be absorbed intoAandBm^2.
Dis called thesuperficialdegree of divergence because a diagram might
diverge even ifD <0, or might be finite even ifD≥0. The latter can
happen if there are cancellations amongℓ’s in the numerator. Quantum
electrodynamics provides an example of this phenomenon that we will en-
counter in Part III; see problem 62.3. For now we turn our attention to the
case of diagrams withD <0 that nevertheless diverge.
Consider, for example, the diagrams of figs. (18.1) and (18.2). The one-
loop diagram of fig. (18.1) withE= 4 is finite, but the two-loop correction
from the first diagram of fig. (18.2) is not: the bubble on the upper prop-
agator diverges. This is an example of adivergent subdiagram. However,
this is not a problem in this case, because this divergence iscanceled by
the second diagram of fig. (18.2), which has a counterterm vertex in place
of the bubble.
This is the generic situation: divergent subdiagrams are diagrams that,
considered in isolation, haveD≥0. These are precisely the diagrams whose
divergences can be canceled by adjusting theZfactor of the corresponding
tree diagram (in theories where [gn]≥0 for all nonzerogn).
Thus, we expect that theories with couplings whose mass dimensions
are all positive or zero will be renormalizable. A detailed study of the

18: Higher-Order Corrections and Renormalizability 132

properties of the momentum integrals in Feynman diagrams isnecessary
to give a complete proof of this. It turns out to be true without further
restrictions for theories that have spin-zero and spin-one-half fields only.
Theories with spin-one fields are renormalizable ford= 4 if and only if
these spin-one fields are associated with agauge symmetry. We will study
this in Part III.
Theories of fields with spin greater than one are never renormalizable
ford≥4.

Reference Notes
Explicit two-loop calculations inφ^3 theory can be found inCollins,Muta,
andSterman.

Problems
18.1) In any numberdof spacetime dimensions, aDirac fieldΨα(x) car-
ries a spin indexα, and has a kinetic term of the formiΨγμ∂μΨ,
where we have suppressed the spin indices; thegamma matricesγμ
are dimensionless, andΨ = Ψ†γ^0.
a) What is the mass dimension [Ψ] of the field Ψ?
b) Consider interactions of the formgn(ΨΨ)n, wheren≥2 is an
integer. What is the mass dimension [gn] ofgn?
c) Consider interactions of the formgm,nφm(ΨΨ)n, whereφis a scalar
field, andm≥1 andn≥1 are integers. What is the mass dimension
[gm,n] ofgm,n?
d) Ind= 4 spacetime dimensions, which of these interactions are
allowed in a renormalizable theory?

19: Perturbation Theory to All Orders 133

19 Perturbation Theory to All Orders (18)
Prerequisite: 18
In section 18, we found that, generally, a theory is renormalizable if all
of its lagrangian coefficients have positive or zero mass dimension. In this
section, usingφ^3 theory in six dimensions as our example, we will see how
to construct a finite expression for a scattering amplitude to arbitrarily
high order in theφ^3 couplingg.
We begin by summing all one-particle irreducible diagrams with two
external lines; this gives us the self-energy Π(k^2 ). We next sum all 1PI
diagrams with three external lines; this gives us the three-point vertex
functionV 3 (k 1 ,k 2 ,k 3 ). Order by order ing, we must adjust the value
of the lagrangian coefficientsZφ,Zm, andZg to maintain the conditions
Π(−m^2 ) = 0, Π′(−m^2 ) = 0, andV 3 (0, 0 ,0) =g.
Next we will construct then-point vertex functionsVn(k 1 ,...,kn) with
4 ≤n≤E, where Eis the number of external lines in the process of
interest. We compute these using askeleton expansion. This means that
we draw all the contributing 1PI diagrams, but omit diagramsthat include
either propagator or three-point vertex corrections. Thatis, we include
only diagrams that are not only 1PI, but also 2PI and 3PI: theyremain
connected when any one, two, or three lines are cut. (Cuttingthree lines
may isolate a single tree-level vertex, but nothing more complicated.) Then
we take the propagators and vertices in these diagrams to be given by the
exactpropagator∆ ̃(k^2 ) = (k^2 +m^2 −Π(k^2 ))−^1 and vertexV 3 (k 1 ,k 2 ,k 3 ),
rather than by the tree-level propagator∆( ̃ k^2 ) = (k^2 +m^2 )−^1 and vertex
g. We then sum theseskeleton diagramsto getVnfor 4≤n≤E. Order
by order ing, this procedure is equivalent to computingVnby summing
the usual set of contributing 1PI diagrams.
Next we draw alltree-level diagrams that contribute to the process
of interest (which has E external lines), including not only three-point
vertices, but alson-point vertices forn= 3, 4 ,...,E. Then we evaluate
these diagrams using the exact propagator∆ ̃(k^2 ) for internal lines, and
the exact 1PI verticesVn; external lines are assigned a factor of one.^1 We
sum these tree diagrams to get the scattering amplitude; loop corrections
have all been accounted for already in∆ ̃(k^2 ) andVn. Order by order in
g, this procedure is equivalent to computing the scattering amplitude by
summing the usual set of contributing diagrams.
Thus we now know how to compute an arbitrary scattering amplitude

(^1) This is because, in the LSZ formula, each Klein-Gordon wave operator becomes (in
momentum space) a factor ofki^2 +m^2 that multiplies each external propagator, leaving
behind only the residue of the pole in that propagator atk^2 i=−m^2 ; by construction,
this residue is one.

19: Perturbation Theory to All Orders 134

to arbitrarily high order. The procedure is the same in any quantum field
theory; only the form of the propagators and vertices change, depending
on the spins of the fields.
The tree-level diagrams of the final step can be thought of as the Feyn-
man diagrams of aquantum action(oreffective action, orquantum effective
action) Γ(φ). There is a simple and interesting relationship between the ef-
fective action Γ(φ) and the sum of connected diagrams with sourcesiW(J).
We derive it in section 21.

Reference Notes
The detailed procedure for renormalization at higher orders is discussed in
Coleman,Collins,Muta, andSterman.

20: Two-Particle Elastic Scattering at One Loop 135

20 Two-Particle Elastic Scattering at One Loop (19)
Loop
Prerequisite: 19
We now illustrate the general rules of section 19 by computing the two-
particle elastic scattering amplitude, including all one-loop corrections, in
φ^3 theory in six dimensions. Elastic means that the number of outgoing
particles (of each species, in more general contexts) is thesame as the
number of incoming particles (of each species).
We computed the amplitude for this process at tree level in section 10,
with the result

iTtree=^1 i(ig)^2
[
∆( ̃ −s) +∆( ̃ −t) +∆( ̃ −u)
]
, (20.1)
where∆( ̃ −s) = 1/(−s+m^2 −iǫ) is the free-field propagator, ands,t, and
uare the Mandelstam variables. Later we will need to rememberthatsis
positive, thattanduare negative, and thats+t+u= 4m^2.
The exact scattering amplitude is given by the diagrams of fig. (20.1),
with all propagators and vertices interpreted asexactpropagators and ver-
tices. (Recall, however, that each external propagator contributes only the
residue of the pole atk^2 =−m^2 , and that this residue is one; thus the fac-
tor associated with each external line is simply one.) We getthe one-loop
approximation to the exact amplitude by using the one-loop expressions
for the internal propagators and vertices. We thus have

iT 1 −loop=^1 i
(
[iV 3 (s)]^2 ∆ ̃(−s) + [iV 3 (t)]^2 ∆ ̃(−t) + [iV 3 (u)]^2 ∆ ̃(−u)
)
+iV 4 (s,t,u), (20.2)
where, suppressing theiǫ’s,

∆ ̃(−s) =^1
−s+m^2 −Π(−s)
, (20.3)
Π(−s) =^12 α
∫ 1
0
dxD 2 (s) ln
(
D 2 (s)/D 0
)
− 121 α(−s+m^2 ), (20.4)
V 3 (s)/g= 1−^12 α
∫
dF 3 ln
(
D 3 (s)/m^2
)
, (20.5)
V 4 (s,t,u) =^16 g^2 α
∫
dF 4
[
1
D 4 (s,t)
+
1
D 4 (t,u)
+
1
D 4 (u,s)
]
. (20.6)

Hereα=g^2 /(4π)^3 , the Feynman integration measure is
∫
dFnf(x) = (n−1)!

∫ 1
0
dx 1 ...dxnδ(x 1 +...+xn−1)f(x)
20: Two-Particle Elastic Scattering at One Loop 136

= (n−1)!
∫ 1
0
dx 1
∫ 1 −x 1
0
dx 2 ...
∫ 1 −x 1 −...−xn− 2
0
dxn− 1
×f(x)
∣∣
∣
xn=1−x 1 −...−xn− 1
, (20.7)
and we have defined

D 2 (s) =−x(1−x)s+m^2 , (20.8)
D 0 = +[1−x(1−x)]m^2 , (20.9)
D 3 (s) =−x 1 x 2 s+ [1−(x 1 +x 2 )x 3 ]m^2 , (20.10)
D 4 (s,t) =−x 1 x 2 s−x 3 x 4 t+ [1−(x 1 +x 2 )(x 3 +x 4 )]m^2. (20.11)
We obtainV 3 (s) from the general three-point functionV 3 (k 1 ,k 2 ,k 3 ) by set-
ting two of the threek^2 ito−m^2 , and the third to−s. We obtainV 4 (s,t,u)
from the general four-point functionV 4 (k 1 ,...,k 4 ) by setting all fourki^2
to−m^2 , (k 1 +k 2 )^2 to−s, (k 1 +k 3 )^2 to−t, and (k 1 +k 4 )^2 to−u. (Recall
that the vertex functions are defined with all momenta treated as incoming;
here we have identified−k 3 and−k 4 as the outgoing momenta.)
Eqs. (20.2–20.11) are formidable expressions. To gain someintuition
about them, let us consider the limit of high-energy, fixed angle scattering,
where we takes,|t|, and|u|all much larger thanm^2. Equivalently, we are
considering the amplitude in the limit of zero particle mass.
We can then setm^2 = 0 inD 2 (s),D 3 (s), andD 4 (s,t). For the self-
energy, we get

Π(−s) =−^12 αs
∫ 1
0
dxx(1−x)
[
ln
(
−s
m^2
)
+ ln
(
x(1−x)
1 −x(1−x)
)]
+ 121 αs
=− 121 αs
[
ln(−s/m^2 ) + 3−π
√
3
]
. (20.12)

Thus,

∆ ̃(−s) =^1
−s−Π(−s)
=−
1
s
(
1 + 121 α
[
ln(−s/m^2 ) + 3−π
√
3
])
+O(α^2 ). (20.13)
The appropriate branch of the logarithm is found by replacingsbys+iǫ.
Forsreal and positive,−slies just below the negative real axis, and so

ln(−s) = lns−iπ. (20.14)
Fort(oru), which is negative, we have instead

ln(−t) = ln|t|,
lnt= ln|t|+iπ. (20.15)
20: Two-Particle Elastic Scattering at One Loop 137

k

k 1 k 1

k (^2) k
2
k 1
k 2
k 1
k 2
k 1 k 1
k 2
k 1 k 1
k 2
k 1 +k 2
k 1
k 2
k 1 k 2

1
k 2

Figure 20.1: The Feynman diagrams contributing to the two-particle elastic
scattering amplitude; a double line stands for the exact propagator^1 i∆ ̃(k),
a circle for the exact three-point vertexV 3 (k 1 ,k 2 ,k 3 ), and a square for the
exact four-point vertexV 4 (k 1 ,k 2 ,k 3 ,k 4 ). An external line stands for the
unit residue of the pole atk^2 =−m^2.

20: Two-Particle Elastic Scattering at One Loop 138

For the three-point vertex, we get
V 3 (s)/g= 1−^12 α
∫
dF 3
[
ln(−s/m^2 ) + ln(x 1 x 2 )
]
,
= 1−^12 α
[
ln(−s/m^2 )− 3
]
, (20.16)
where the same comments about the appropriate branch apply.
For the four-point vertex, the integral over the Feynman parameters
can be done in closed form, with the result
∫
dF 4
D 4 (s,t)

= −
3
s+t
(
π^2 +
[
ln(s/t)
] 2 )
= +
3
u
(
π^2 +
[
ln(s/t)
] 2 )
, (20.17)
where the second line follows froms+t+u= 0.
Putting all of this together, we have

T 1 −loop=g^2
[
F(s,t,u) +F(t,u,s) +F(u,s,t)
]
, (20.18)
where

F(s,t,u)≡ −
1
s
(
1 −^1112 α
[
ln(−s/m^2 ) +c
]
−^12 α
[
ln(t/u)
] 2 )
, (20.19)
andc= (6π^2 +π

√
3 −39)/11 = 2.33. This is a typical result of a loop
calculation: the original tree-level amplitude is corrected by powers of log-
arithms of kinematic variables.

Problems
20.1) Verify eq. (20.17).

20.2) Compute theO(α) correction to the two-particle scattering amplitude
at threshold, that is, fors= 4m^2 andt=u= 0, corresponding to
zero three-momentum for both the incoming and outgoing particles.

21: The Quantum Action 139

21 The Quantum Action (19)
Prerequisite: 19
In section 19, we saw how to compute (inφ^3 theory ind= 6 dimensions) the
1PI vertex functionsVn(k 1 ,...,kn) forn≥4 via theskeleton expansion:
draw all Feynman diagrams withnexternal lines that are one-, two-, and
three-particle irreducible, and compute them using the exact propagator
∆ ̃(k^2 ) and three-point vertex functionV 3 (k 1 ,k 2 ,k 3 ).
We now define the quantum action(oreffective action, orquantum
effective action)

Γ(φ)≡
1
2
∫ ddk
(2π)dx
φ ̃(−k)
(
k^2 +m^2 −Π(k^2 )
)
φ ̃(k)
+
∑∞
n=3
1
n!
∫
ddk 1
(2π)d
...
ddkn
(2π)d
(2π)dδd(k 1 +...+kn)
×Vn(k 1 ,...,kn)φ ̃(k 1 )...φ ̃(kn), (21.1)
whereφ ̃(k) =

∫
ddxe−ikxφ(x). The quantum action has the property that
thetree-levelFeynman diagrams it generates give thecompletescattering
amplitude of the original theory.
In this section, we will determine the relationship betweenΓ(φ) and the
sum of connected diagrams with sources,iW(J), introduced in section 9.
Recall thatW(J) is related to the path integral

Z(J) =
∫
Dφexp
[
iS(φ) +i
∫
ddxJφ
]
, (21.2)
whereS=

∫
ddxLis the action, via
Z(J) = exp[iW(J)]. (21.3)
Consider now the path integral
ZΓ(J)≡
∫
Dφexp
[
iΓ(φ) +i
∫
ddxJφ
]
(21.4)
= exp[iWΓ(J)]. (21.5)
WΓ(J) is given by the sum of connected diagrams (with sources) in which
each line represents the exact propagator, and eachn-point vertex rep-
resents the exact 1PI vertexVn. WΓ(J) would be equal to W(J) if we
included only tree diagrams inWΓ(J).

21: The Quantum Action 140

We can isolate the tree-level contribution to a path integral by means of
the following trick. Introduce a dimensionless parameter that we will call
̄h, and the path integral

ZΓ, ̄h(J)≡
∫
Dφexp
[
i
̄h
(
Γ(φ) +
∫
ddxJφ
)]
(21.6)
= exp[iWΓ, ̄h(J)]. (21.7)
In a given connected diagram with sources, every propagator(including
those that connect to sources) is multiplied by ̄h, every source by 1/ ̄h, and
every vertex by 1/ ̄h. The overall factor of ̄his then ̄hP−E−V, whereV is the
number of vertices,Eis the number of sources (equivalently, the number of
external lines after we remove the sources), andP is the number of prop-
agators (external and internal). We next note thatP−E−V is equal to
L−1, whereLis the number of closed loops. This can be seen by counting
the number of internal momenta and the constraints among them. Specif-
ically, assign an unfixed momentum to each internal line; there areP−E
of these momenta. Then theV vertices provideV constraints. One lin-
ear combination of these constraints gives overall momentum conservation,
and so does not constrain the internal momenta. Therefore, the number of
internal momenta left unfixed by the vertex constraints is (P−E)−(V−1),
and the number of unfixed momenta is the same as the number of loopsL.
So,WΓ, ̄h(J) can be expressed as a power series in ̄hof the form

WΓ, ̄h(J) =
∑∞
L=0
̄hL−^1 WΓ,L(J). (21.8)
If we take the formal limit of ̄h→0, the dominant term is the one with
L= 0, which is given by the sum of tree diagrams only. This is just what
we want. We conclude that

W(J) =WΓ,L=0(J). (21.9)
Next we perform the path integral in eq. (21.6) by the method of station-
ary phase. We find the point (actually, the field configuration) at which
the exponent is stationary; this is given by the solution of thequantum
equation of motion
δ
δφ(x)
Γ(φ) =−J(x). (21.10)

LetφJ(x) denote the solution of eq. (21.10) with a specified source function
J(x). Then the stationary-phase approximation toZΓ, ̄h(J) is

ZΓ, ̄h(J) = exp
[
i
̄h
(
Γ(φJ) +
∫
ddxJφJ
)
+O( ̄h^0 )
]
. (21.11)

21: The Quantum Action 141

Combining the results of eqs. (21.7), (21.8), (21.9), and (21.11), we find

W(J) = Γ(φJ) +
∫
ddxJφJ. (21.12)
This is the main result of this section.
Let us explore it further. Recall from section 9 that the vacuum expec-
tation value of the field operatorφ(x) is given by

〈 0 |φ(x)| 0 〉=
δ
δJ(x)
W(J)
∣∣
∣∣
J=0
. (21.13)
Now consider what we get if we do not setJ= 0 after taking the derivative:

〈 0 |φ(x)| 0 〉J≡
δ
δJ(x)
W(J). (21.14)
This is the vacuum expectation value ofφ(x) in the presence of a nonzero
source functionJ(x). We can get some more information about it by using
eq. (21.12) forW(J). Making use of the product rule for derivatives, we
have

〈 0 |φ(x)| 0 〉J=
δ
δJ(x)
Γ(φJ) +φJ(x) +
∫
d^6 y J(y)
δφJ(y)
δJ(x)
. (21.15)
We can evaluate the first term on the right-hand side by using the chain
rule,
δ
δJ(x)

Γ(φJ) =
∫
d^6 y
δΓ(φJ)
δφJ(y)
δφJ(y)
δJ(x)
. (21.16)
Then we can combine the first and third terms on the right-handside of
eq. (21.15) to get

〈 0 |φ(x)| 0 〉J=
∫
d^6 y
[
δΓ(φJ)
δφJ(y)
+J(y)
]
δφJ(y)
δJ(x)
+φJ(x). (21.17)
Now we note from eq. (21.10) that the factor in large bracketson the right-
hand side of eq. (21.17) vanishes, and so

〈 0 |φ(x)| 0 〉J=φJ(x). (21.18)
That is, the vacuum expectation value of the field operatorφ(x) in the
presence of a nonzero source function is also the solution tothe quantum
equation of motion, eq. (21.10).
We can also write the quantum action in terms of aderivative expansion,

Γ(φ) =
∫
ddx
[
−U(φ)−^12 Z(φ)∂μφ∂μφ+...
]
, (21.19)
21: The Quantum Action 142

where the ellipses stand for an infinite number of terms with more and more
derivatives, andU(φ) andZ(φ) are ordinary functions (not functionals)
ofφ(x). U(φ) is called thequantum potential(oreffective potential, or
quantum effective potential), and it plays an important conceptual role in
theories with spontaneous symmetry breaking; see section 31. However, it
is rarely necessary to compute it explicitly, except in those cases where we
are unable to do so.

Reference Notes
Construction of the quantum action is discussed inColeman,Itzykson &
Zuber,Peskin & Schroeder, and Weinberg II.

Problems
21.1) Show that

Γ(φ) =W(Jφ)−
∫
ddxJφφ , (21.20)
whereJφ(x) is the solution of
δ
δJ(x)
W(J) =φ(x) (21.21)
for a specifiedφ(x).
21.2)Symmetries of the quantum action. Suppose that we have a set of
fieldsφa(x), and that both the classical actionS(φ) and the integra-
tion measureDφare invariant under

φa(x)→
∫
ddy Rab(x,y)φb(y) (21.22)
for some particular functionRab(x,y). TypicallyRab(x,y) is a con-
stant matrix times δd(x−y), or a finite number of derivatives of
δd(x−y); see sections 22, 23, and 24 for some examples.
a) Show thatW(J) is invariant under
Ja(x)→
∫
ddy Jb(y)Rba(y,x). (21.23)
b) Use eqs. (21.20) and (21.23) to show that the quantum action Γ(φ)
is invariant under eq. (21.22). This is an important result that we will
use frequently.
21: The Quantum Action 143

21.3) Consider performing the path integral in the presenceof abackground
field φ ̄(x); we define

exp[iW(J; ̄φ)]≡
∫
Dφexp
[
iS(φ+ ̄φ) +i
∫
ddxJφ
]
. (21.24)

ThenW(J; 0) is the originalW(J) of eq. (21.3). We also define the
quantum action in the presence of the background field,
Γ(φ; ̄φ)≡W(Jφ; ̄φ)−
∫
ddxJφφ , (21.25)
whereJφ(x) is the solution of
δ
δJ(x)
W(J; ̄φ) =φ(x) (21.26)
for a specifiedφ(x). Show that
Γ(φ; ̄φ) = Γ(φ+ ̄φ; 0), (21.27)
where Γ(φ; 0) is the original quantum action of eq. (21.1).
22: Continuous Symmetries and Conserved Currents 144

22 Continuous Symmetries and Conserved Currents (8)
Currents
Prerequisite: 8
Suppose we have a set of scalar fields φa(x), and a lagrangian density
L(x) =L(φa(x),∂μφa(x)). Consider what happens toL(x) if we make
an infinitesimal changeφa(x)→φa(x) +δφa(x) in each field. We have
L(x)→L(x) +δL(x), whereδL(x) is given by the chain rule,

δL(x) =
∂L
∂φa(x)
δφa(x) +
∂L
∂(∂μφa(x))
∂μδφa(x). (22.1)
Next consider the classical equations of motion (also knownas the Euler-
Lagrange equations, or thefield equations), given by the action principle

δS
δφa(x)
= 0, (22.2)
whereS=

∫
d^4 yL(y) is the action, andδ/δφa(x) is a functional derivative.
(For definiteness, we work in four spacetime dimensions, though our re-
sults will apply in any number.) We have (with repeated indices implicitly
summed)

δS
δφa(x)
=
∫
d^4 y
δL(y)
δφa(x)
=
∫
d^4 y
[
∂L(y)
∂φb(y)
δφb(y)
δφa(x)
+
∂L(y)
∂(∂μφb(y))
δ(∂μφb(y))
δφa(x)
]
=
∫
d^4 y
[
∂L(y)
∂φb(y)
δbaδ^4 (y−x) +
∂L(y)
∂(∂μφb(y))
δba∂μδ^4 (y−x)
]
=
∂L(x)
∂φa(x)
−∂μ
∂L(x)
∂(∂μφa(x))
. (22.3)
We can use this result to make the replacement

∂L(x)
∂φa(x)
→∂μ
∂L(x)
∂(∂μφa(x))
+
δS
δφa(x)
(22.4)
in eq. (22.1). Then, combining two of the terms, we get

δL(x) =∂μ
(
∂L(x)
∂(∂μφa(x))
δφa(x)
)
+
δS
δφa(x)
δφa(x). (22.5)
22: Continuous Symmetries and Conserved Currents 145

Next we identify the object in large parentheses in eq. (22.5) as theNoether
current

jμ(x)≡
∂L(x)
∂(∂μφa(x))
δφa(x). (22.6)
Eq. (22.5) then implies

∂μjμ(x) =δL(x)−
δS
δφa(x)
δφa(x). (22.7)
If the classical field equations are satisfied, then the second term on the
right-hand side of eq. (22.7) vanishes.
The Noether current plays a special role if we can find a set of in-
finitesimal field transformations that leaves the lagrangian unchanged, or
invariant. In this case, we haveδL= 0, and we say that the lagrangian has
acontinuous symmetry. From eq. (22.7), we then have∂μjμ= 0 whenever
the field equations are satisfied, and we say that the Noether current is
conserved. In terms of its space and time components, this means that

∂
∂t
j^0 (x) +∇·j(x) = 0. (22.8)
If we interpretj^0 (x) as acharge density, andj(x) as the correspondingcur-
rent density, then eq. (22.8) expresses the local conservation of this charge.
Let us see an example of this. Consider a theory of acomplex scalar
field with lagrangian

L=−∂μφ†∂μφ−m^2 φ†φ−^14 λ(φ†φ)^2. (22.9)
We can also rewriteLin terms of two real scalar fields by setting φ=
(φ 1 +iφ 2 )/

√
2 to get
L=−^12 ∂μφ 1 ∂μφ 1 −^12 ∂μφ 2 ∂μφ 2 −^12 m^2 (φ^21 +φ^22 )− 161 λ(φ^21 +φ^22 )^2. (22.10)
In the form of eq. (22.9), it is obvious thatLis left invariant by the trans-
formation
φ(x)→e−iαφ(x), (22.11)

whereαis a real number. This is called aU(1) transformation, a transfor-
mation by a unitary 1×1 matrix. In terms ofφ 1 andφ 2 , this transformation
reads (
φ 1 (x)
φ 2 (x)

)
→
(
cosα sinα
−sinα cosα
)(
φ 1 (x)
φ 2 (x)
)
. (22.12)

If we think of (φ 1 ,φ 2 ) as a two-component vector, then eq. (22.12) is just
a rotation of this vector in the plane by angleα. Eq. (22.12) is called an

22: Continuous Symmetries and Conserved Currents 146

SO(2) transformation, a transformation by an orthogonal 2×2 matrix with
a special value of the determinant (namely +1, as opposed to−1, the only
other possibility for an orthogonal matrix). We have learned that a U(1)
transformation can be mapped into an SO(2) transformation.
The infinitesimal form of eq. (22.11) is

φ(x)→ φ(x)−iαφ(x),
φ†(x)→φ†(x) +iαφ†(x), (22.13)
whereαis now infinitesimal. In eq. (22.6), we should treatφandφ†as in-
dependent fields. It is also conventional to scale the infinitesimal parameter
out of the current, so that we have

αjμ=
∂L
∂(∂μφ)
δφ+
∂L
∂(∂μφ†)
δφ†
= (−∂μφ†)(−iαφ) + (−∂μφ)(+iαφ†)
=αIm(φ†
↔
∂μφ), (22.14)
whereA

↔
∂μB≡A∂μB−(∂μA)B. Canceling outα, we find that the Noether
current is
jμ= Im(φ†

↔
∂μφ). (22.15)
We can also repeat this exercise using the SO(2) form of the trans-
formation. For infinitesimal α, eq. (22.12) becomes δφ 1 = +αφ 2 and
δφ 2 =−αφ 1. Then the Noether current is given by

αjμ=
∂L
∂(∂μφ 1 )
δφ 1 +
∂L
∂(∂μφ 2 )
δφ 2
= (−∂μφ 1 )(+αφ 2 ) + (−∂μφ 2 )(−αφ 1 )
=α(φ 1
↔
∂μφ 2 ), (22.16)
which is (hearteningly) equivalent to eq. (22.14).
Let us define the Noether charge

Q≡
∫
d^3 xj^0 (x) =
∫
d^3 xIm(φ†
↔
∂^0 φ), (22.17)
and investigate its properties. If we integrate eq. (22.8) overd^3 x, use Gauss’s
law to write the volume integral of∇·jas a surface integral, and assume
that the boundary conditions at infinity fixj(x) = 0 on that surface, then

22: Continuous Symmetries and Conserved Currents 147

we find thatQis constant in time. To get a better idea of the physical
implications of this, let us rewriteQusing the free-field expansions

φ(x) =
∫
̃dk
[
a(k)eikx+b∗(k)e−ikx
]
,
φ†(x) =
∫
̃dk
[
b(k)eikx+a∗(k)e−ikx
]
. (22.18)

We have writtena∗(k) andb∗(k) rather thana†(k) andb†(k) because so
far our discussion has been about the classical field theory. In a theory
with interactions, these formulae (and their first time derivatives) are valid
at any one particular time (say,t=−∞). Then, we can plug them into
eq. (22.17), and find (after some manipulation similar to what we did for
the hamiltonian in section 3)

Q=
∫
dk ̃
[
a∗(k)a(k)−b(k)b∗(k)]. (22.19)
In the quantum theory, this becomes an operator that counts the number
ofaparticles minus the number ofbparticles. This number is then time-
independent, and so the scattering amplitude vanishes identically for any
process that changes the value ofQ. This can be seen directly from the
Feynman rules, which conserveQat every vertex.
To better understand the implications of the Noether current in the
quantum theory, we begin by considering the path integral,

Z(J) =
∫
Dφei[S+
∫
d^4 y Jaφa]. (22.20)
The value ofZ(J) is unchanged if we make the change of variableφa(x)→
φa(x) +δφa(x), withδφa(x) an arbitrary infinitesimal shift that (we as-
sume) leaves the measureDφinvariant. Thus we have

0 =δZ(J)
=i
∫
Dφei[S+
∫
d^4 y Jbφb]
∫
d^4 x
(
δS
δφa(x)
+Ja(x)
)
δφa(x). (22.21)
We can now takenfunctional derivatives with respect toJaj(xj), and then
setJ= 0, to get

0 =
∫
DφeiS
∫
d^4 x
[
i
δS
δφa(x)
φa 1 (x 1 )...φan(xn)
+
∑n
j=1
φa 1 (x 1 )...δaajδ^4 (x−xj)...φan(xn)
]
δφa(x). (22.22)
22: Continuous Symmetries and Conserved Currents 148

Sinceδφa(x) is arbitrary, we can drop it (and the integral overd^4 x). Then,
since the path integral computes the vacuum expectation value of the time-
ordered product, we have

0 =i〈 0 |T
δS
δφa(x)
φa 1 (x 1 )...φan(xn)| 0 〉
+
∑n
j=1
〈 0 |Tφa 1 (x 1 )...δaajδ^4 (x−xj)...φan(xn)| 0 〉. (22.23)
These are theSchwinger-Dyson equationsfor the theory.
To get a feel for them, let us look at free-field theory for a single real
scalar field, for whichδS/δφ(x) = (∂^2 x−m^2 )φ(x). Forn= 1 we get

(−∂^2 x+m^2 )i〈 0 |Tφ(x)φ(x 1 )| 0 〉=δ^4 (x−x 1 ). (22.24)
That the Klein-Gordon wave operator should sit outside the time-ordered
product (and hence act on the time-ordering step functions)is clear from
the path integral form of eq. (22.22). We see from eq. (22.24)that the free-
field propagator, ∆(x−x 1 ) =i〈 0 |Tφ(x)φ(x 1 )| 0 〉, is a Green’s function for
the Klein-Gordon wave operator, a fact we first learned in section 8.
More generally, we can write

〈 0 |T
δS
δφa(x)
φa 1 (x 1 )...φan(xn)| 0 〉= 0 for x 6 =x 1 ,...,n. (22.25)
We see that the classical equation of motion is satisfied by a quantum field
inside a correlation function, as long as its spacetime argument differs from
those of all the other fields. When this is not the case, we get extracontact
terms.
Let us now consider a theory that has a continuous symmetry and a
corresponding Noether current. Take eq. (22.22), and setδφa(x) to be the
infinitesimal change inφa(x) that results inδL(x) = 0. Now sum over the
indexa, and use eq. (22.7). The result is theWard(orWard-Takahashi)
identity

0 =∂μ〈 0 |Tjμ(x)φa 1 (x 1 )...φan(xn)| 0 〉
+i
∑n
j=1
〈 0 |Tφa 1 (x 1 )...δφaj(x)δ^4 (x−xj)...φan(xn)| 0 〉. (22.26)
Thus, conservation of the Noether current holds in the quantum theory,
with the current inside a correlation function, up to contact terms with a
specific form that depends on the details of the infinitesimaltransformation
that leavesLinvariant.

22: Continuous Symmetries and Conserved Currents 149

The Noether current is also useful in a slightly more generalcontext.
Suppose we have a transformation of the fields such thatδL(x) is not zero,
but instead is a total divergence:δL(x) =∂μKμ(x) for someKμ(x). Then
there is still a conserved current, now given by

jμ(x) =
∂L(x)
∂(∂μφa(x))
δφa(x)−Kμ(x). (22.27)
An example of this is provided by the symmetry ofspacetime translations.
We transform the fields viaφa(x)→φa(x−a), whereaμis a constant four-
vector. The infinitesimal version of this isφa(x)→φa(x)−aν∂νφa(x), and
so we haveδφa(x) =−aν∂νφa(x). Under this transformation, we obviously
haveL(x)→ L(x−a), and soδL(x) =−aν∂νL(x) =−∂ν(aνL(x)). Thus
in this caseKν(x) =−aνL(x), and the conserved current is

jμ(x) =
∂L(x)
∂(∂μφa(x))
(−aν∂νφa(x))−aμL(x)
=aνTμν(x), (22.28)
where we have defined thestress-energyorenergy-momentum tensor

Tμν(x)≡ −
∂L(x)
∂(∂μφa(x))
∂νφa(x) +gμνL(x). (22.29)
For a renormalizable theory of a set of real scalar fieldsφa(x), the
lagrangian takes the form

L=−^12 ∂μφa∂μφa−V(φ), (22.30)
whereV(φ) is a polynomial in theφa’s. In this case

Tμν=∂μφa∂νφa+gμνL. (22.31)
In particular,
T^00 =^12 Π^2 a+^12 (∇φa)^2 +V(φ), (22.32)

where Πa =∂ 0 φa is the canonical momentum conjugate to the fieldφa.
We recognizeT^00 as thehamiltonian densityHthat corresponds to the
lagrangian density of eq. (22.30). Then, by Lorentz symmetry,T^0 jmust be
the corresponding momentum density. We have

T^0 j=∂^0 φa∂jφa=−Πa∇jφa. (22.33)
To check that this is a sensible result, we use the free-field expansion for
a set of real scalar fields [the same as eq. (22.18) but withb(k) =a(k) for
each field]; then we find that the momentum operator is given by

Pj=
∫
d^3 xT^0 j(x) =
∫
dk k ̃ ja†a(k)aa(k), (22.34)
22: Continuous Symmetries and Conserved Currents 150

which is just what we would expect. We therefore identify theenergy-
momentum four-vectoras

Pμ=
∫
d^3 xT^0 μ(x). (22.35)
Recall that in section 2 we defined thespacetime translation operator
as
T(a)≡exp(−iPμaμ), (22.36)

and announced that it had the property that

T(a)−^1 φa(x)T(a) =φa(x−a). (22.37)
Now that we have an explicit formula forPμ, we can check this. This is
easiest to do for infinitesimalaμ; then eq. (22.37) becomes

[φa(x),Pμ] =^1 i∂μφa(x). (22.38)
This can indeed be verified by using the canonical commutation relations
forφa(x) and Πa(x).
One more symmetry we can investigate is Lorentz symmetry. Ifwe make
an infinitesimal Lorentz transformation, we haveφa(x)→φa(x+δω·x),
whereδω·xis shorthand forδωνρxρ. This case is very similar to that of
spacetime translations; the only difference is that the translation parameter
aνis nowxdependent,aν→−δωνρxρ. The resulting conserved current is

Mμνρ(x) =xνTμρ(x)−xρTμν(x), (22.39)
and it obeys∂μMμνρ = 0, with the derivative contracted with the first
index.Mμνρis antisymmetric on its second two indices; this comes about
becauseδωνρis antisymmetric. The conserved charges associated with this
current are
Mνρ=

∫
d^3 xM^0 νρ(x), (22.40)
and these are thegenerators of the Lorentz group that were introduced
in section 2. Again, we can use the canonical commutation relations for
the fields to check that the Lorentz generators have the rightcommutation
relations, both with the fields and with each other.

Reference Notes
The path-integral approach to Ward identities is treated inmore de-
tail inPeskin & Schroeder. An operator-based derivation can be found in
Weinberg I.

22: Continuous Symmetries and Conserved Currents 151

Problems
22.1) For the Noether current of eq. (22.6), and assuming thatδφadoes not
involve time derivatives, use the canonical commutation relations to
show that
[φa,Q] =iδφa, (22.41)
whereQis the Noether charge.

22.2) Use the canonical commutation relations to verify eq.(22.38).

22.3) a) WithTμνgiven by eq. (22.31), compute the equal-time (x^0 =y^0 )
commutators [T^00 (x),T^00 (y)], [T^0 i(x),T^00 (y)], and [T^0 i(x),T^0 j(y)].
b) Use your results to verify eqs. (2.17), (2.19), and (2.20).

23: Discrete Symmetries:P,T,C, andZ 152

23 Discrete Symmetries: P,T,C, and Z
Prerequisite: 22
In section 2, we studied theproper orthochronousLorentz transformations,
which are continuously connected to the identity. In this section, we will
consider the effects ofparity,

Pμν= (P−^1 )μν=



+1
− 1
− 1
− 1


. (23.1)
andtime reversal,

Tμν= (T−^1 )μν=



− 1
+1
+1
+1


. (23.2)
We will also consider certain other discrete transformations such ascharge
conjugation.
Recall from section 2 that for every proper orthochronous Lorentz trans-
formation Λμνthere is an associated unitary operatorU(Λ) with the prop-
erty that
U(Λ)−^1 φ(x)U(Λ) =φ(Λ−^1 x). (23.3)

Thus for parity and time-reversal, we expect that there are corresponding
unitary operators

P≡U(P), (23.4)
T≡U(T), (23.5)
such that

P−^1 φ(x)P =φ(Px), (23.6)
T−^1 φ(x)T =φ(Tx). (23.7)
There is, however, an extra possible complication. Since theP and
T matrices are their own inverses, a second parity or time-reversal trans-
formation should transform all observables back into themselves. Using
eqs. (23.6) and (23.7), along withP^2 = 1 andT^2 = 1, we see that

P−^2 φ(x)P^2 =φ(x), (23.8)
T−^2 φ(x)T^2 =φ(x). (23.9)
23: Discrete Symmetries:P,T,C, andZ 153

Sinceφ(x) is a hermitian operator, it is in principle an observable, and so
eqs. (23.8) and (23.9) are just what we expect. However, another possibility
for the parity transformation of the field, different from eqs. (23.6) and
(23.7) but nevertheless consistent with eqs. (23.8) and (23.9), is

P−^1 φ(x)P =−φ(Px), (23.10)
T−^1 φ(x)T =−φ(Tx). (23.11)
This possible extra minus sign cannot arise for proper orthochronous Lorentz
transformations, because they are continuously connectedto the identity,
and for the identity transformation (that is, no transformation at all), we
must obviously have the plus sign.
If the minus sign appears on the right-hand side, we say that the field
isodd under parity(or time reversal). If a scalar field is odd under parity,
we sometimes say that it is apseudoscalar.^1
So, how do we know which is right, eqs. (23.6) and (23.7), or eqs. (23.10)
and (23.11)? The general answer is that we get to choose, but there is a
key principle to guide our choice: if at all possible, we wantto defineP
andT so that the lagrangian density is even,

P−^1 L(x)P = +L(Px), (23.12)
T−^1 L(x)T = +L(Tx). (23.13)
Then, after we integrate overd^4 xto get the actionS, the action will be
invariant. This means that parity and time-reversal areconserved.
For theories with spin-zero fields only, it is clear that the choice of
eqs. (23.6) and (23.7) always leads to eqs. (23.12) and (23.13), and so there is
no reason to flirt with eqs. (23.10) and (23.11). For theoriesthat also include
spin-one-half fields, certain scalar bilinears in these fields are necessarily odd
under parity and time reversal, as we will see in section 40. If a scalar field
couples to such a bilinear, then eqs. (23.12) and (23.13) will hold if and only
if we choose eqs. (23.10) and (23.11) for that scalar, and so that is what we
must do.
There is one more interesting fact about the time-reversal operatorT:
it isantiunitary, rather than unitary.Antiunitarymeans thatT−^1 iT=−i.
To see why this must be the case, consider a Lorentz transformation of
the energy-momentum four-vector,

U(Λ)−^1 PμU(Λ) = ΛμνPν. (23.14)
(^1) It is still a scalar under proper orthochronous Lorentz transformations; that is,
eq. (23.3) still holds. Thus the appellationscalaroften means eq. (23.3), andeither
eq. (23.6)oreq. (23.10), and that is how we will use the term.

23: Discrete Symmetries:P,T,C, andZ 154

For parity and time-reversal, we therefore expect

P−^1 PμP =PμνPν, (23.15)
T−^1 PμT =TμνPν. (23.16)
In particular, forμ= 0, we expectP−^1 HP = +H andT−^1 HT =−H.
The first of these is fine; it says the hamiltonian is invariantunder parity,
which is what we want.^2 However, eq. (23.16) is a disaster: it says that the
hamiltonian is invariant under time-reversal if and only ifH=−H, which
is possible only ifH= 0.
Can we just put an extra minus sign on the right-hand side of eq. (23.16),
as we did for eq. (23.11)? The answer is no. We constructedPμexplicitly
in terms of the fields in section 22, and it is easy to check thatchoosing
eq. (23.11) for the fields does not yield an extra minus sign ineq. (23.16)
for the energy-momentum four-vector.
Let us reconsider the origin of eq. (23.14). We first recall that the space-
time translation operator

T(a) = exp(−iP·a). (23.17)
(which should not be confused with the time-reversal operatorT) trans-
forms a scalar field according to

T(a)−^1 φ(x)T(a) =φ(x−a). (23.18)
The spacetime translation operator is a scalar with a spacetime coordinate
as a label; by analogy with eq. (23.3), we should have

U(Λ)−^1 T(a)U(Λ) =T(Λ−^1 a). (23.19)
Now, treataμas infinitesimal in eq. (23.19) to get

U(Λ)−^1 (I−iaμPμ)U(Λ) =I−i(Λ−^1 )νμaμPν
=I−iΛμνaμPν. (23.20)
For time-reversal, this becomes

T−^1 (I−iaμPμ)T=I−iTμνaμPν. (23.21)
If we now identify the coefficients of−iaμon each side, we get eq. (23.16),
which is bad. In order to get the extra minus sign that we need,we must
impose the antiunitary condition

T−^1 iT=−i. (23.22)
(^2) When spin-one-half fields are present, it may be that no operator exists that satisfies
either eq. (23.6) or eq. (23.10) and also eq. (23.15); in thiscase we say that parity is
explicitly broken.

23: Discrete Symmetries:P,T,C, andZ 155

We then find
T−^1 PμT=−TμνPν (23.23)

instead of eq. (23.16). This yieldsT−^1 HT = +H, which is the correct
expression of time-reversal invariance.
We turn now to other unitary operators that change the signs of scalar
fields, but do nothing to their spacetime arguments. Supposewe have a
theory with real scalar fieldsφa(x), and a unitary operatorZthat obeys

Z−^1 φa(x)Z=ηaφa(x), (23.24)
whereηais either +1 or−1 for each field. We will callZaZ 2 operator, be-
cause Z 2 is the additive group of the integers modulo 2, which is equivalent
to the multiplicative group of +1 and−1. This also implies thatZ^2 = 1,
and soZ−^1 =Z. (For theories with spin-zero fields only, the same is also
true ofPandT, but things are more subtle for higher spin, as we will see
in Part II.)
Consider the theory of a complex scalar fieldφ= (φ 1 +iφ 2 )/

√
2 that
was introduced in section 22, with lagrangian

L=−∂μφ†∂μφ−m^2 φ†φ−^14 λ(φ†φ)^2 (23.25)
=−^12 ∂μφ 1 ∂μφ 1 −^12 ∂μφ 2 ∂μφ 2 −^12 m^2 (φ^21 +φ^22 )− 161 λ(φ^21 +φ^22 )^2 .(23.26)
In the form of eq. (23.25),Lis obviously invariant under the U(1) transfor-
mation
φ(x)→e−iαφ(x). (23.27)

In the form of eq. (23.26), Lis obviously invariant under the equivalent
SO(2) transformation,
(
φ 1 (x)
φ 2 (x)

)
→
(
cosα sinα
−sinα cosα
)(
φ 1 (x)
φ 2 (x)
)
. (23.28)

However, it is also obvious thatLhas an additional discrete symmetry,

φ(x)↔φ†(x) (23.29)
in the form of eq. (23.25), or equivalently
(
φ 1 (x)
φ 2 (x)

)
→
(
+1 0
0 − 1
)(
φ 1 (x)
φ 2 (x)
)
. (23.30)

in the form of eq. (23.26). This discrete symmetry is calledcharge conju-
gation. It always occurs as a companion to a continuous U(1) symmetry.
In terms of the two real fields, it enlarges the group from SO(2) (the group

23: Discrete Symmetries:P,T,C, andZ 156

of 2×2 orthogonal matrices with determinant +1) to O(2) (the group of
2 ×2 orthogonal matrices).
We can implement charge conjugation by means of a particularZ 2 op-
eratorCthat obeys
C−^1 φ(x)C=φ†(x), (23.31)

or equivalently

C−^1 φ 1 (x)C= +φ 1 (x), (23.32)
C−^1 φ 2 (x)C=−φ 2 (x). (23.33)
We then have
C−^1 L(x)C=L(x), (23.34)

and so charge conjugation is a symmetry of the theory. Physically, it implies
that the scattering amplitudes are unchanged if we exchangeall thea-type
particles (which have charge +1) with all theb-type particles (which have
charge−1). This means, in particular, that theaandbparticles must have
exactly the same mass. We say thatbisa’santiparticle.
More generally, we can also have Z 2 symmetries that are not related
to antiparticles. Consider, for example,φ^4 theory, whereφis a real scalar
field with lagrangian

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 − 241 λφ^4. (23.35)
If we define the Z 2 operatorZvia

Z−^1 φ(x)Z=−φ(x), (23.36)
thenLis obviously invariant. We therefore haveZ−^1 HZ=H, or equiva-
lently [Z,H] = 0, whereHis the hamiltonian. If we assume that (as usual)
the ground state is unique, then, sinceZ commutes withH, the ground
state must also be an eigenstate ofZ. We can fix the phase ofZ[which is
undetermined by eq. (23.36)] via

Z| 0 〉=Z−^1 | 0 〉= +| 0 〉. (23.37)
Then, using eqs. (23.36) and (23.37), we have

〈 0 |φ(x)| 0 〉=〈 0 |ZZ−^1 φ(x)ZZ−^1 | 0 〉
=−〈 0 |φ(x)| 0 〉. (23.38)
Since〈 0 |φ(x)| 0 〉is equal to minus itself, it must be zero. Thus, as long as
the ground state is unique, the Z 2 symmetry ofφ^4 theory guarantees that
the field has zero vacuum expectation value. We therefore do not need to
enforce this condition with a countertermY φ, as we did inφ^3 theory. (The
assumption of a unique ground state does not necessarily hold, however, as
we will see in section 30.)

24: Nonabelian Symmetries 157

24 Nonabelian Symmetries (22)
Prerequisite: 22
Consider the theory (introduced in section 22) of a two real scalar fieldsφ 1
andφ 2 with

L=−^12 ∂μφ 1 ∂μφ 1 −^12 ∂μφ 2 ∂μφ 2 −^12 m^2 (φ^21 +φ^22 )− 161 λ(φ^21 +φ^22 )^2 .(24.1)
We can generalize this to the case ofNreal scalar fieldsφiwith

L=−^12 ∂μφi∂μφi−^12 m^2 φiφi− 161 λ(φiφi)^2 , (24.2)
where a repeated index is summed. This lagrangian is clearlyinvariant
under the SO(N) transformation

φi(x)→Rijφj(x), (24.3)
whereRis an orthogonal matrix with a positive determinant: RT=R−^1 ,
detR= +1. This largrangian is also clearly invariant under the Z 2 trans-
formationφi(x)→ −φi(x), which enlarges SO(N) to O(N); see section

However, in this section we will be concerned only with the continuous
SO(N) part of the symmetry.
Next we will need some results from group theory. Consider aninfinites-
imal SO(N) transformation,
Rij=δij+θij+O(θ^2 ). (24.4)
Orthogonality ofRijimplies thatθijis real and antisymmetric. It is con-
venient to expressθijin terms of a basis set of hermitian matrices (Ta)ij.
The indexaruns from 1 to^12 N(N−1), the number of linearly independent,
hermitian, antisymmetric,N×Nmatrices. We can, for example, choose
eachTato have a single nonzero entry−iabove the main diagonal, and
a corresponding +ibelow the main diagonal. These matrices obey the
normalization condition

Tr(TaTb) = 2δab. (24.5)
In terms of them, we can write

θjk=−iθa(Ta)jk, (24.6)
whereθais a set of^12 N(N−1) real, infinitesimal parameters.
TheTa’s are thegenerator matricesof SO(N). The product of any two
SO(N) transformations is another SO(N) transformation; this implies (see

24: Nonabelian Symmetries 158

problem 24.2) that the commutator of any two generator matrices must be
a linear combination of generator matrices,

[Ta,Tb] =ifabcTc. (24.7)
The numerical factorsfabcare thestructure coefficientsof the group, and
eq. (24.7) specifies itsLie algebra. Iffabc= 0, the group isabelian. Other-
wise, it isnonabelian. Thus, U(1) and SO(2) are abelian groups (since they
each have only one generator that obviously must commute with itself),
and SO(N) forN≥3 is nonabelian.
If we multiply eq. (24.7) on the right byTd, take the trace, and use
eq. (24.5), we find

fabd=−^12 iTr
(
[Ta,Tb]Td
)
. (24.8)

Using the cyclic property of the trace, we find thatfabdmust be completely
antisymmetric. Taking the complex conjugate of eq. (24.8) (and remember-
ing that theTa’s are hermitian matrices), we find thatfabdmust be real.
The simplest nonabelian group is SO(3). In this case, we can choose
(Ta)ij =−iεaij, whereεijk is the completely antisymmetric Levi-Civita
symbol, withε^123 = +1. The commutation relations become

[Ta,Tb] =iεabcTc. (24.9)
That is, the structure coefficients of SO(3) are given byfabc=εabc.
Consider now a theory withNcomplexscalar fieldsφi, and a lagrangian

L=−∂μφ†i∂μφi−m^2 φ†iφi−^14 λ(φ†iφi)^2 , (24.10)
where a repeated index is summed. This lagrangian is clearlyinvariant
under the U(N) transformation

φi(x)→Uijφj(x), (24.11)
whereU is a unitary matrix: U† =U−^1. We can writeUij =e−iθU ̃ij,
whereθis a real parameter and detU ̃ij= +1;U ̃ijis called aspecialunitary
matrix. Clearly the product of two special unitary matricesis another
special unitary matrix; theN×Nspecial unitary matrices form the group
SU(N). The group U(N) is thedirect productof the group U(1) and the
group SU(N); we write U(N) = U(1)×SU(N).
Consider an infinitesimal SU(N) transformation,

U ̃ij=δij−iθa(Ta)ij+O(θ^2 ), (24.12)
whereθais a set of real, infinitesimal parameters. Unitarity ofU ̃implies
that the generator matricesTa are hermitian, and detU ̃ = +1 implies

24: Nonabelian Symmetries 159

that eachTais traceless. (This follows from the general matrix formula
ln detA= Tr lnA.) The indexaruns from 1 toN^2 −1, the number of lin-
early independent, hermitian, traceless,N×Nmatrices. We can choose
these matrices to obey the normalization condition of eq. (24.5). For SU(2),
the generators can be chosen to be the Pauli matrices; the structure coeffi-
cients of SU(2) then turn out to befabc= 2εabc, the same as those of SO(3),
up to an irrelevant overall factor [which could be removed bychanging the
numerical factor on right-hand side of eq. (24.5) from 2 to^12 ].
For SU(N), we can choose theTa’s in the following way. First, there
are the SO(N) generators, with one−iabove the main diagonal a corre-
sponding +ibelow; there are^12 N(N−1) of these. Next, we get another set
by putting one +1 above the main diagonal and a corresponding+1 below;
there are^12 N(N−1) of these. Finally, there are diagonal matrices withn
1’s along the main diagonal, followed a single entry−n, followed by zeros
[times an overall normalization constant to enforce eq. (24.5)]; the areN− 1
of these. The total isN^2 −1, as required.
However, if we examine the lagrangian of eq. (24.10) more closely, we
find that it is actually invariant under a larger symmetry group, namely
SO(2N). To see this, write each complex scalar field in terms of two real
scalar fields,φj= (φj 1 +iφj 2 )/

√
Then
φ†jφj=^12 (φ^211 +φ^212 +...+φ^2 N 1 +φ^2 N 2 ). (24.13)
Thus, we have 2N real scalar fields that enterLsymmetrically, and so
the actual symmetry group of eq. (24.10) is SO(2N), rather than just the
obvious subgroup U(N).
We will, however, meet the SU(N) groups again in Parts II and III,
where they will play a more important role.

Problems
24.1) Show thatθijin eq. (24.4) must be antisymmetric ifRis orthogonal.

24.2) By considering the SO(N) transformationR′−^1 R−^1 R′R, where R
andR′are independent infinitesimal SO(N) transformations, prove
eq. (24.7).

24.3) a) Find the Noether currentjaμfor the transformation of eq. (24.6).

b) Show that [φi,Qa] = (Ta)ijφj, whereQais the Noether charge.
c) Use this result, eq. (24.7), and the Jacobi identity (see problem 2.8)
to show that [Qa,Qb] =ifabcQc.
24: Nonabelian Symmetries 160

24.4) The elements of the group SO(N) can be defined asN×Nmatrices
Rthat satisfy
Rii′Rjj′δi′j′=δij. (24.14)
The elements of thesymplectic groupSp(2N) can be defined as 2N×
2 NmatricesSthat satisfy

Sii′Sjj′ηi′j′=ηij, (24.15)
where thesymplectic metric ηij is antisymmetric, ηij =−ηji, and
squares to minus the identity:η^2 =−I. One way to writeηis
η=
(
0 I
−I 0
)
, (24.16)
whereIis theN×Nidentity matrix. Find the number of generators
of Sp(2N).
25: Unstable Particles and Resonances 161

25 Unstable Particles and Resonances (14)
Prerequisite: 14
Consider a theory of two real scalar fields,φandχ, with lagrangian

L=−^12 ∂μφ∂μφ−^12 m^2 φφ^2 −^12 ∂μχ∂μχ−^12 m^2 χχ^2 +^12 gφχ^2 +^16 hφ^3. (25.1)
This theory is renormalizable in six dimensions, wheregandhare dimen-
sionless coupling constants.
Let us assume thatmφ> 2 mχ. Then it is kinematically possible for
theφparticle to decay into twoχparticles. The amplitude for this process
is given at tree level by the Feynman diagram of fig. (25.1), and is simply
T =g. We can also choose to definegas the value of the exactφχ^2 vertex
functionV 3 (k,k′ 1 ,k 2 ′) when all three particles are on shell: k^2 =−m^2 φ,
k′ 12 =k′ 22 =−m^2 χ. This implies that

T=g (25.2)
exactly.
According to the formulae of section 11, the differential decay rate (in
the rest frame of the initialφparticle) is

dΓ =
1
2 mφ
dLIPS 2 |T|^2 , (25.3)
wheredLIPS 2 is the Lorentz invariant phase space differential for two out-
going particles, introduced in section 11. We must make a slight adaptation
for six dimensions:

dLIPS 2 ≡(2π)^6 δ^6 (k′ 1 +k′ 2 −k)dk ̃′ 1 dk ̃′ 2. (25.4)
Herek= (mφ, 0 ) is the energy-momentum of the decaying particle, and

dk ̃= d
(^5) k
(2π)^52 ω

(25.5)
is the Lorentz-invariant phase-space differential for one particle. Recall that
we can also write it as

dk ̃= d
(^6) k
(2π)^6
2 πδ(k^2 +m^2 χ)θ(k^0 ), (25.6)
whereθ(x) is the unit step function. Performing the integral overk^0 turns
eq. (25.6) into eq. (25.5).

25: Unstable Particles and Resonances 162

k

k 1

k 2

Figure 25.1: The tree-level Feynman diagram for the decay ofaφparticle
(dashed line) into twoχparticles (solid lines).

Repeating for six dimensions what we did in section 11 for four dimen-
sions, we find

dLIPS 2 =
|k′ 1 |^3
4(2π)^4 mφ
dΩ, (25.7)
where|k′ 1 |=^12 (m^2 φ− 4 m^2 χ)^1 /^2 is the magnitude of the spatial momentum
of one of the outgoing particles. We can now plug this into eq.(25.3), and
use

∫
dΩ = Ω 5 = 2π^5 /^2 /Γ(^52 ) =^83 π^2. We also need to divide by a symmetry
factor of two, due to the presence of two identical particlesin the final state.
The result is

Γ =
1
2
·
1
2 mφ
∫
dLIPS 2 |T|^2 (25.8)
= 121 πα(1− 4 m^2 χ/m^2 φ)^3 /^2 mφ, (25.9)
whereα=g^2 /(4π)^3.
However, as we discussed in section 11, we have a conceptual problem.
According to our development of the LSZ formula in section 5,each incom-
ing and outgoing particle should correspond to a single-particle state that
is an exact eigenstate of the exact hamiltonian. This is clearly not the case
for a particle that can decay.
Let us, then, compute something else instead: the correction to theφ
propagator from a loop ofχparticles, as shown in fig. (25.2). The diagram
is the same as the one we already analyzed in section 14, except that the
internal propagators containmχinstead ofmφ. (There is also a contri-
bution from a loop ofφparticles, but we can ignore it if we assume that
h≪g.) We have

Π(k^2 ) =^12 α
∫ 1
0
dxDlnD−A′k^2 −B′m^2 φ, (25.10)
where
D=x(1−x)k^2 +m^2 χ−iǫ , (25.11)

25: Unstable Particles and Resonances 163

Figure 25.2: A loop ofχparticles correcting theφpropagator.
andA′andB′are the finite counterterm coefficients that remain after the
infinities have been absorbed. We now try to fixA′ andB′ by imposing
the usual on-shell conditions Π(−m^2 φ) = 0 and Π′(−m^2 φ) = 0.
But, we have a problem. Fork^2 =−m^2 φandmφ> 2 mχ,Dis negative
for part of the range ofx. Therefore lnDhas an imaginary part. This
imaginary part cannot be canceled byA′andB′, sinceA′andB′must be
real: they are coefficients of hermitian operators in the lagrangian. The
best we can do is Re Π(−m^2 φ) = 0 and Re Π′(−m^2 φ) = 0. Imposing these
gives

Π(k^2 ) =^12 α
∫ 1
0
dxDln(D/|D 0 |)− 121 α(k^2 +m^2 φ), (25.12)
where
D 0 =−x(1−x)m^2 φ+m^2 χ. (25.13)
Now let us compute the imaginary part of Π(k^2 ). This arises from the
integration rangex− < x < x+, wherex± =^12 ±^12 (1 +m^2 χ/k^2 )^1 /^2 are
the roots ofD= 0 whenk^2 <− 4 m^2 χ. In this range, Im lnD=−iπ; the
minus sign arises because, according to eq. (25.11),Dhas a small negative
imaginary part. Now we have

Im Π(k^2 ) =−^12 πα
∫x+
x−
dxD
=− 121 πα(1 + 4m^2 χ/k^2 )^3 /^2 k^2 (25.14)
whenk^2 <− 4 m^2 χ. Evaluating eq. (25.14) atk^2 =−m^2 φ, we get

Im Π(−m^2 φ) = 121 πα(1− 4 m^2 χ/m^2 φ)^3 /^2 m^2 φ. (25.15)
From this and eq. (25.9), we see that

Im Π(−m^2 φ) =mφΓ. (25.16)
This is not an accident. Instead, it is a general rule. We willargue
this in two ways: first, from the mathematics of Feynman diagrams, and
second, from the physics of resonant scattering in quantum mechanics.

25: Unstable Particles and Resonances 164

We begin with the mathematics of Feynman diagrams. Return tothe
diagrammatic expression for Π(k^2 ), before we evaluated any of the integrals:

Π(k^2 ) =−^12 ig^2
∫
d^6 ℓ 1
(2π)^6
d^6 ℓ 2
(2π)^6
(2π)^6 δ^6 (ℓ 1 +ℓ 2 −k)
×
1
ℓ^21 +m^2 χ−iǫ
1
ℓ^22 +m^2 χ−iǫ
−(Ak^2 +Bm^2 φ). (25.17)
Here, for later convenience, we have assigned the internal lines momenta
ℓ 1 andℓ 2 , and explicitly included the momentum-conserving delta function
that fixes one of them. We can take the imaginary part of Π(k^2 ) by using
the identity
1
x−iǫ

=P
1
x
+iπδ(x), (25.18)
wherePmeans the principal part. We then get, in a shorthand notation,

Im Π(k^2 ) =−^12 g^2
∫(
P 1 P 2 −π^2 δ 1 δ 2
)
. (25.19)

Next, we notice that the integral in eq. (25.17) is the Fourier transform
of [∆(x−y)]^2 , where

∆(x−y) =
∫
d^6 k
(2π)^6
eik(x−y)
k^2 +m^2 χ−iǫ
(25.20)
is the Feynman propagator. Recall (from problem 8.5) that wecan get the
retarded or advanced propagator (rather than the Feynman propagator)
by replacing theǫin eq. (25.20) with, respectively,−sǫor +sǫ, wheres≡
sign(k^0 ). Therefore, in eq. (25.19), replacingδ 1 with−s 1 δ 1 andδ 2 with
+s 2 δ 2 yields an integral that is the real part of the Fourier transform of
∆ret(x−y)∆adv(x−y). But this product is zero, because the first factor
vanishes whenx^0 ≥y^0 , and the second whenx^0 ≤y^0. So we can subtract
the modified integrand from the original without changing the value of the
integral. Thus we have

Im Π(k^2 ) =^12 g^2 π^2
∫
(1 +s 1 s 2 )δ 1 δ 2. (25.21)
The factor of 1+s 1 s 2 vanishes ifℓ^01 andℓ^02 have opposite signs, and equals 2
if they have the same sign. Because the delta function in eq. (25.17) enforces
ℓ^01 +ℓ^02 =k^0 , andk^0 =mφis positive, bothℓ^01 andℓ^02 must be positive.

25: Unstable Particles and Resonances 165

So we can replace the factor of 1 +s 1 s 2 in eq. (25.21) with 2θ(ℓ^01 )θ(ℓ^02 ).
Rearranging the numerical factors, we have

Im Π(k^2 ) =^14 g^2
∫ d (^6) ℓ
1
(2π)^6
d^6 ℓ 2
(2π)^6
(2π)^6 δ^6 (ℓ 1 +ℓ 2 −k)
× 2 πδ(ℓ^21 +m^2 χ)θ(ℓ^01 ) 2πδ(ℓ^22 +m^2 χ)θ(ℓ^02 ). (25.22)
If we now setk^2 =−m^2 φ, use eqs. (25.4) and (25.6), and recall thatT =g
is the decay amplitude, we can rewrite eq. (25.22) as
Im Π(−m^2 φ) =^14
∫
dLIPS 2 |T|^2. (25.23)
Comparing eqs. (25.8) and (25.23), we see that we indeed have
Im Π(−m^2 φ) =mφΓ. (25.24)
This relation persists at higher orders in perturbation theory. Our anal-
ysis can be generalized to give theCutkosky rulesfor computing the imag-
inary part of any Feynman diagram, but this is beyond the scope of our
current interest.
To get a more physical understanding of this result, recall that in non-
relativistic quantum mechanics, a metastable state with energy E 0 and
angular momentum quantum numberℓshows up as aresonance in the
partial-wave scattering amplitude,
fℓ(E)∼

1
E−E 0 +iΓ/ 2
. (25.25)
If we imagine convolving this amplitude with a wave packetψ ̃(E)e−iEt, we
will find a time dependence

ψ(t)∼
∫
dE
1
E−E 0 +iΓ/ 2
ψ ̃(E)e−iEt
∼e−iE^0 t−Γt/^2. (25.26)
Therefore|ψ(t)|^2 ∼e−Γt, and we identify Γ as the inverse lifetime of the
metastable state.
In the relativistic case, consider the scattering processχχ→χχ. The
contributing diagrams from the effective action are those of fig. (20.1),
where the exact internal propagator can be eitherφorχ. Suppose that
the center-of-mass energy squaredsis close tom^2 φ. Since theφprogator
has a pole nears=m^2 φ,s-channelφexchange, shown in fig. (25.3), makes
the dominant contribution to theχχscattering amplitude. We then have

T ≃
g^2
−s+m^2 φ−Π(−s)
. (25.27)
25: Unstable Particles and Resonances 166

Figure 25.3: Forsnearm^2 φ, the dominant contribution toχχscattering is
s-channelφexchange.

Here we have used the fact that the exactφχχvertex has the valuegwhen
all three particles are on-shell. Now let us write

s= (mφ+ε)^2 ≃m^2 φ+ 2mφε , (25.28)
whereε≪mφis the amount of energy by which our incoming particles are
off resonance. We find

T ≃
−g^2 / 2 mφ
ε+ Π(−m^2 φ)/ 2 mφ
. (25.29)
Recalling that Re Π(−m^2 φ) = 0, and comparing with eq. (25.25), we see that
we should make the identification of eq. (25.24).

Reference Notes
The Cutkosky rules are discussed in more detail inPeskin & Schroeder.
More details on resonances can be found inWeinberg I.

26: Infrared Divergences 167

26 Infrared Divergences (20)
Prerequisite: 20
In section 20, we computed theφφ→φφscattering amplitude inφ^3 theory
in six dimensions in the high-energy limit (s,|t|, and|u|all much larger
thanm^2 ). We found that

T =T 0
[
1 −^1112 α
(
ln(s/m^2 ) +O(m^0 )
)
+O(α^2 )
]
, (26.1)
whereT 0 =−g^2 (s−^1 +t−^1 +u−^1 ) is the tree-level result, and theO(m^0 )
term includes everything without alarge logarithm that blows up in the
limitm→0.^1
Suppose we are interested in the limit of massless particles. The large
log is then problematic, since it blows up in this limit. Whatdoes this
mean?
It means we have made a mistake. Actually, two mistakes. In this
section, we will remedy one of them.
Throughout the physical sciences, it is necessary to make various ide-
alizations in order to make progress. (Recall the “masslesssprings” and
“frictionless planes” of freshman mechanics.) Sometimes these idealiza-
tions can lead us into trouble, and that is one of the things that has gone
wrong here.
We have assumed that we can isolate individual particles. The reasoning
behind this was explained in section 5, and it depends on the existence of an
energy gap between the one-particle states and the multiparticle continuum.
However, this gap vanishes if the theory includes massless particles. In this
case, it is possible that the scattering process involved the creation of some
extra very low energy (orsoft) particles that escaped detection. Or, there
may have been some extra soft particles hiding in the initialstate that
discreetly participated in the scattering process. Or, what was seen as a
single high-energy particle may actually have been two or more particles
that were moving colinearly and sharing the energy.
Let us, then, correct our idealization of a perfect detectorand account
for these possibilities. We will work withφ^3 theory, initially indspacetime
dimensions.
LetT be the amplitude for some scattering process inφ^3 theory. Now
consider the possibility that one of the outgoing particlesin this process
splits into two, as shown in fig. (26.1). The amplitude for this new process

(^1) In writingTin this form, we have traded factors of lntand lnufor lnsby first using
lnt= lns+ ln(t/s), and then hiding the ln(t/s) terms in theO(m^0 ) catchall.

26: Infrared Divergences 168

k 2

k 1

k

Figure 26.1: An outgoing particle splits into two. The gray circle stands
for the sum of all diagrams contributing to the original amplitudeiT.

is given in terms ofT by

Tsplit=ig
−i
k^2 +m^2
T , (26.2)
wherek=k 1 +k 2 , andk 1 andk 2 are the on-shell four-momenta of the
two particles produced by the split. (For notational convenience, we drop
our usual primes on the outgoing momenta.) The key point is this: in the
massless limit, it is possible for 1/(k^2 +m^2 ) to diverge.
To understand the physical consequences of this possibility, we should
compute an appropriate cross-section. To get the cross section for the
original process (without the split), we multiply|T|^2 bydk ̃(as well as by
similar differentials for other outgoing particles, and by an overall energy-
momentum delta function). For the process with the split, wemultiply
|Tsplit|^2 by^12 dk ̃ 1 dk ̃ 2 instead ofdk ̃. (The factor of one-half is for counting
of identical particles.) If we assume that (due to some imperfection) our
detector cannot tell whether or not the one particle actually split into two,
then we should (according to the usual rules of quantum mechanics) add
the probabilities for the two events, which are distinguishable in principle.
We can therefore define an effectively observable squared-amplitude via

|T|^2 obsdk ̃=|T|^2 dk ̃+|Tsplit|^212 ̃dk 1 dk ̃ 2 +.... (26.3)
Here the ellipses stand for all other similar processes involving emission of
one or more extra particles in the final state, or absorption of one or more
extra particles in the initial state.
We can simplify eq. (26.3) by including a factor of

1 = (2π)d−^12 ω δd−^1 (k 1 +k 2 −k)dk ̃ (26.4)
26: Infrared Divergences 169

in the second term. Now all terms in eq. (26.3) include a factor of ̃dk, so
we can drop it. Then, using eq. (26.2), we get

|T|^2 obs≡|T|^2
[
1 +
g^2
(k^2 +m^2 )^2
(2π)d−^12 ω δd−^1 (k 1 +k 2 −k)^12 ̃dk 1 dk ̃ 2 +...
]
.
(26.5)
Now we come to the point: in the massless limit, the phase space integral
in the second term in eq. (26.5) can diverge. This is because,form= 0,

k^2 = (k 1 +k 2 )^2 =− 4 ω 1 ω 2 sin^2 (θ/2), (26.6)
whereθis the angle between the spatial momentak 1 andk 2 , andω 1 , 2 =
|k 1 , 2 |. Also, form= 0,

dk ̃ 1 dk ̃ 2 ∼(ωd 1 −^3 dω 1 ) (ωd 2 −^3 dω 2 ) (sind−^3 θdθ). (26.7)
Therefore, for smallθ,

dk ̃ 1 dk ̃ 2
(k^2 )^2
∼
dω 1
ω^51 −d
dω 2
ω 25 −d
dθ
θ^7 −d
. (26.8)
Thus the integral over eachωdiverges at the low end ford≤4, and the
integral overθdiverges at the low end ford≤6. These divergent integrals
would be cut off (and rendered finite) if we kept the massmnonzero, as
we will see below.
Our discussion leads us to expect that them→0 divergence in the
second term of eq. (26.5) shouldcancel them→0 divergence in the loop
correction to|T|^2. We will now see how this works (or fails to work) in detail
for the familiar case of two-particle scattering in six spacetime dimensions,
whereT is given by eq. (26.1). Ford= 6, there is no problem with soft
particles (corresponding to the small-ωdivergence), but there is a problem
with collinear particles (corresponding to the small-θdivergence).
Let us assume that our imperfect detector cannot tell one particle from
two nearly collinear particles if the angleθbetween their spatial momenta
is less than some small angleδ. Since we ultimately want to take them→ 0
limit, we will evaluate eq. (26.5) withm^2 /k^2 ≪δ^2 ≪1.
We can immediately integrate overd^5 k 2 using the delta function, which
results in settingk 2 =k−k 1 everywhere. Letβthen be the angle between
k 1 (which is still to be integrated over) andk(which is fixed). For two-
particle scattering,|k|=^12

√
sin the limitm→0. We then have
(2π)^52 ω δ^5 (k 1 +k 2 −k)^12 dk ̃ 1 dk ̃ 2 →
Ω 4
4(2π)^5
ω
ω 1 ω 2
|k 1 |^4 d|k 1 |sin^3 β dβ ,
(26.9)
26: Infrared Divergences 170

where Ω 4 = 2π^2 is the area of the unit four-sphere. Now letγbe the angle
betweenk 2 andk. The geometry of this trio of vectors impliesθ=β+γ,
|k 1 |= (sinγ/sinθ)|k|, and|k 2 |= (sinβ/sinθ)|k|. All three of the angles are
small and positive, and it then is useful to writeβ=xθandγ= (1−x)θ,
with 0≤x≤1 andθ≤δ≪1.
In the low mass limit, we can safely setm= 0 everywhere in eq. (26.5)
except in the propagator, 1/(k^2 +m^2 ). Then, expanding to leading order
in bothθandm, we find (after some algebra)

k^2 +m^2 ≃−x(1−x)k^2
[
θ^2 + (m^2 /k^2 )f(x)
]
, (26.10)
wheref(x) = (1−x+x^2 )/(x−x^2 )^2. Everywhere else in eq. (26.5), we can
safely setω 1 =|k 1 |= (1−x)|k|andω 2 =|k 2 |=x|k|. Then, changing the
integration variables in eq. (26.9) from|k 1 |andβtoxandθ, we get

|T|^2 obs=|T|^2
[
1 +
g^2 Ω 4
4(2π)^5
∫ 1
0
x(1−x)dx
∫δ
0
θ^3 dθ
[θ^2 + (m^2 /k^2 )f(x)]^2
+...
]
.
(26.11)
Performing the integral overθyields

1
2 ln(δ
(^2) k (^2) /m (^2) )− 1
2 lnf(x)−
1

(26.12)
Then, performing the integral overxand using Ω 4 = 2π^2 andα=g^2 /(4π)^3 ,
we get
|T|^2 obs=|T|^2
[
1 + 121 α
(
ln(δ^2 k^2 /m^2 ) +c
)
+...
]
, (26.13)
wherec= (4− 3
√
3 π)/3 =− 4 .11.
The displayed correction term accounts for the possible splitting ofone
of the two outgoing particles. Obviously, there is an identical correction
for the other outgoing particle. Less obviously (but still true), there is
an identical correction for each of the two incoming particles. (A glib
explanation is that we are computing an effective amplitude-squared, and
this is the same for the reverse process, with in and outgoingparticles
switched. So in and out particles should be treated symmetrically.) Then,
since we have a total of four in and out particles (before accounting for any
splitting),

|T|^2 obs=|T|^2
[
1 + 124 α
(
ln(δ^2 k^2 /m^2 ) +c
)
+O(α^2 )
]
. (26.14)

We have now accounted for theO(α) corrections due to the failure of
our detector to separate two particles whose spatial momenta are nearly

26: Infrared Divergences 171

parallel. Combining this with eq. (26.1), and recalling thatk^2 =^14 s, we get

|T|^2 obs=|T 0 |^2
[
1 −^116 α
(
ln(s/m^2 ) +O(m^0 )
)
+O(α^2 )
]
×
[
1 +^13 α
(
ln(δ^2 s/m^2 ) +O(m^0 )
)
+O(α^2 )
]
=|T 0 |^2
[
1 −α
(
3
2 ln(s/m
(^2) ) + 1
3 ln(1/δ
(^2) ) +O(m (^0) )
)
+O(α^2 )
]

. (26.15)

We now have two kinds of large logs. One is ln(1/δ^2 ); this factor depends
on the properties of our detector. If we build a very good detector, one
for whichαln(1/δ^2 ) is not small, then we will have to do more work, and
calculate higher-order corrections to eq. (26.15).
The other large log is our original nemesis ln(s/m^2 ). This factor blows
up in the massless limit. This means that there is still a mistake hidden
somewhere in our analysis.

Reference Notes
Infrared divergences in quantum electrodynamics are discussed inBrown
andPeskin & Schroeder. More general treatments can be found inSterman
andWeinberg I.

27: Other Renormalization Schemes 172

27 Other Renormalization Schemes (26)
Prerequisite: 26
To find the remaining mistake in eq. (26.15), we must review our renor-
malization procedure. Recall our result from section 14 forthe one-loop
correction to the propagator,

Π(k^2 ) =−
[
A+^16 α
(
1
ε+
1
2
)]
k^2 −
[
B+α
(
1
ε+
1
2
)]
m^2
+^12 α
∫ 1
0
dxDln(D/μ^2 ) +O(α^2 ), (27.1)
whereα=g^2 /(4π)^3 andD=x(1−x)k^2 +m^2. The derivative of Π(k^2 ) with
respect tok^2 is

Π′(k^2 ) =−
[
A+^16 α
(
1
ε+
1
2
)]
+^12 α
∫ 1
0
dxx(1−x)
[
ln(D/μ^2 ) + 1
]
+O(α^2 ). (27.2)
We previously determinedAandBvia the requirements Π(−m^2 ) = 0 and
Π′(−m^2 ) = 0. The first condition ensures that the exact propagator∆ ̃(k^2 )
has a pole atk^2 =−m^2 , and the second ensures that the residue of this
pole is one. Recall that the field must be normalized in this way for the
validity of the LSZ formula.
We now consider the massless limit. We haveD=x(1−x)k^2 , and we
should apparently try to impose Π(0) = Π′(0) = 0. However, Π(0) is now
automatically zero for any values ofAandB, while Π′(0) is ill defined.
Physically, the problem is that the one-particle states areno longer sep-
arated from the multiparticle continuum by a finite gap in energy. Mathe-
matically, the pole in∆ ̃(k^2 ) atk^2 =−m^2 merges with the branch point at
k^2 =− 4 m^2 , and is no longer a simple pole.
The only way out of this difficulty is to change therenormalization
scheme. Let us first see what this means in the casem 6 = 0, where we know
what we are doing.
Let us try making a different choice ofAandB. Specifically, let

A=−^16 αε^1 +O(α^2 ),
B=−α^1 ε+O(α^2 ). (27.3)
Here we have chosenAandBto cancel the infinities, and nothing more;
we say thatAandBhave nofinite parts. This choice represents a different
renormalization scheme. Our original choice (which, up until now, we have
pretended was inescapable!) is called theon-shellor OS scheme. The choice

27: Other Renormalization Schemes 173

of eq. (27.3) is called themodified minimal-subtractionorMS (pronounced
“emm-ess-bar”) scheme. [“Modified” because we introduced μviag →
g ̃με/^2 , withμ^2 = 4πe−γμ ̃^2 ; had we setμ= ̃μinstead, the scheme would be
just plainminimal subtractionor MS.] Now we have

ΠMS(k^2 ) =− 121 α(k^2 + 6m^2 ) +^12 α
∫ 1
0
dxDln(D/μ^2 ) +O(α^2 ), (27.4)
as compared to our old result in the on-shell scheme,

ΠOS(k^2 ) =− 121 α(k^2 +m^2 ) +^12 α
∫ 1
0
dxDln(D/D 0 ) +O(α^2 ), (27.5)
where againD=x(1−x)k^2 +m^2 , andD 0 = [−x(1−x)+1]m^2. Notice that
ΠMS(k^2 ) has a well-definedm→0 limit, whereas ΠOS(k^2 ) does not. On the
other hand, ΠMS(k^2 ) depends explicitly on the fake parameterμ, whereas
ΠOS(k^2 ) does not.
What does this all mean?
First, in theMS scheme, the propagator∆MS(k^2 ) will no longer have a
pole atk^2 =−m^2. The pole will be somewhere else. However,by definition,
the actual physical massmphof the particle is determined by the location
of this pole: k^2 =−m^2 ph. Thus, the lagrangian parametermis no longer
the same asmph.
Furthermore, the residue of this pole is no longer one. Let uscall the
residue R. The LSZ formula must now be corrected by multiplying its
right-hand side by a factor ofR−^1 /^2 for each external particle (incoming
or outgoing). This is because it is the fieldR−^1 /^2 φ(x) that now has unit
amplitude to create a one-particle state.
Note also that, in the LSZ formula, each Klein-Gordon wave operator
should be−∂^2 +m^2 ph, and not−∂^2 +m^2 ; also, each external four-momentum
should square to−m^2 ph, and not−m^2. A review of the derivation of the
LSZ formula clearly shows that each of these mass parametersmust be the
actual particle mass, and not the parameter in the lagrangian.
Finally, in the LSZ formula, each external line will contribute a factor of
Rwhen the associated Klein-Gordon wave operator hits the external prop-
agator and cancels its momentum-space pole, leaving behindthe residueR.
Combined with the correction factor ofR−^1 /^2 for each field, we get a net
factor ofR^1 /^2 for each external line when using theMS scheme. Internal
lines each contribute a factor of (−i)/(k^2 +m^2 ), wheremis the lagrangian-
parameter mass, and each vertex contributes a factor ofiZgg, wheregis
the lagrangian-parameter coupling.
Let us now compute the relation betweenmandmph, and then compute
R. We have
∆MS(k^2 )−^1 =k^2 +m^2 −ΠMS(k^2 ), (27.6)

27: Other Renormalization Schemes 174

and, by definition,
∆MS(−m^2 ph)−^1 = 0. (27.7)

Settingk^2 =−m^2 phin eq. (27.6), using eq. (27.7), and rearranging, we find

m^2 ph=m^2 −ΠMS(−m^2 ph). (27.8)
Since ΠMS(k^2 ) isO(α), we see that the difference betweenm^2 phandm^2 is
O(α). Therefore, on the right-hand side, we can replacem^2 phwithm^2 , and
only make an error ofO(α^2 ). Thus

m^2 ph=m^2 −ΠMS(−m^2 ) +O(α^2 ). (27.9)
Working this out, we get

m^2 ph=m^2 −^12 α
[
1
6 m
(^2) −m (^2) +
∫ 1
0
dxD 0 ln(D 0 /μ^2 )
]
+O(α^2 ), (27.10)
whereD 0 = [1−x(1−x)]m^2. Doing the integrals yields
m^2 ph=m^2
[
1 + 125 α
(
ln(μ^2 /m^2 ) +c′
)
+O(α^2 )
]

. (27.11)

wherec′= (34− 3 π

√
3)/15 = 1.18.
Now, physics should be independent of the fake parameterμ. However,
the right-hand side of eq. (27.11) depends explicitly onμ. It must, be, then,
thatmandαtake on different numerical values asμis varied, in just the
right way to leave physical quantities (likemph) unchanged.
We can use this information to find differential equations that tell us
howmandαchange withμ. For example, take the logarithm of eq. (27.11)
and divide by two to get

lnmph= lnm+ 125 α
(
ln(μ/m) +^12 c′
)
+O(α^2 ). (27.12)
Now differentiate with respect to lnμand requiremphto remain fixed:

0 =
d
dlnμ
lnmph
=
1
m
dm
dlnμ
+ 125 α+O(α^2 ). (27.13)
To get the second line, we had to assume thatdα/dlnμ=O(α^2 ), which
we will verify shortly. Then, rearranging eq. (27.13) gives

dm
dlnμ
=
(
− 125 α+O(α^2 )
)
m. (27.14)
27: Other Renormalization Schemes 175

The factor in large parentheses on the right is called theanomalous dimen-
sionof the mass parameter, and it is often given the nameγm(α).
Turning now to the residueR, we have

R−^1 =
d
dk^2
[
∆MS(k^2 )−^1
]∣∣∣
∣∣
k^2 =−m^2 ph
. (27.15)
Using eq. (27.6), we get

R−^1 = 1−Π′MS(−m^2 ph)
= 1−Π′MS(−m^2 ) +O(α^2 )
= 1 + 121 α
(
ln(μ^2 /m^2 ) +c′′
)
+O(α^2 ), (27.16)
wherec′′= (17− 3 π

√
3)/3 = 0.23.
We can also useMS to define the vertex function. We take
C=−α^1 ε+O(α^2 ), (27.17)
and so

V 3 ,MS(k 1 ,k 2 ,k 3 ) =g
[
1 −^12 α
∫
dF 3 ln(D/μ^2 ) +O(α^2 )
]
(27.18)
whereD=xyk^21 +yzk 22 +zxk 32 +m^2.
Let us now compute theφφ→φφscattering amplitude in our fancy
new renormalization scheme. In the low-mass limit, repeating the steps
that led to eq. (26.1), and including the LSZ correction factor (R^1 /^2 )^4 , we
get
T=R^2 T 0

[
1 −^1112 α
(
ln(s/μ^2 ) +O(m^0 )
)
+O(α^2 )
]
, (27.19)
whereT 0 =−g^2 (s−^1 +t−^1 +u−^1 ) is the tree-level result. Now usingRfrom
eq. (27.16), we find

T =T 0
[
1 −α
(
11
12 ln(s/μ
(^2) ) + 1
6 ln(μ
(^2) /m (^2) ) +O(m (^0) )
)
+O(α^2 )
]

. (27.20)

To get an observable amplitude-squared with an imperfect detector, we
must square eq. (27.20) and multiply it by the correction factor we derived
in section 26,

|T|^2 obs=|T|^2
[
1 +^13 α
(
ln(δ^2 s/m^2 ) +O(m^0 )
)
+O(α^2 )
]
, (27.21)
whereδis the angular resolution of the detector. Combining this with
eq. (27.20), we get

|T|^2 obs=|T 0 |^2
[
1 −α
(
3
2 ln(s/μ
(^2) ) + 1
3 ln(1/δ
(^2) ) +O(m (^0) )
)
+O(α^2 )
]
.
(27.22)

27: Other Renormalization Schemes 176

All factors of lnm^2 have disappeared! Finally, we have obtained an expres-
sion that has a well-definedm→0 limit.
Of course,μis still a fake parameter, and so|T|^2 obscannot depend on
it. It must be, then, that the explicit dependence onμin eq. (27.22) is
canceled by the implicitμdependence ofα. We can use this information
to figure out howαmust vary withμ. Noting that|T 0 |^2 =O(g^4 ) =O(α^2 ),
we have

ln|T|^2 obs=C 1 + 2 lnα+ 3α
(
lnμ+C 2
)
+O(α^2 ), (27.23)
whereC 1 andC 2 are independent ofμandα(but depend on the Mandel-
stam variables). Differentiating with respect to lnμthen gives

0 =
d
dlnμ
ln|T|^2 obs
=
2
α
dα
dlnμ
+ 3α+O(α^2 ), (27.24)
or, after rearranging,

dα
dlnμ
=−^32 α^2 +O(α^3 ). (27.25)
The right-hand side of this equation is called thebeta function.
Returning to eq. (27.22), we are free to choose any convenient value ofμ
that we might like. To avoid introducing unnecessary large logs, we should
chooseμ^2 ∼s.
To compare the results at different values ofs, we need to solve eq. (27.25).
Keeping only the leading term in the beta function, the solution is

α(μ 2 ) =
α(μ 1 )
1 +^32 α(μ 1 ) ln(μ 2 /μ 1 )
. (27.26)
Thus, asμincreases,α(μ) decreases. A theory with this property is said
to beasymptotically free. In this case, the tree-level approximation (in the
MS scheme withμ^2 ∼s) becomes better and better at higher and higher
energies.
Of course, the opposite is true as well: asμdecreases,α(μ) increases.
As we go to lower and lower energies, the theory becomes more and more
strongly coupled.
If the particle mass is nonzero, this process stops atμ ∼m. This
is because the minimum value ofsis 4m^2 , and so the factor of ln(s/μ^2 )
becomes an unwanted large log forμ≪m. We should therefore not use

27: Other Renormalization Schemes 177

values ofμbelowm. Perturbation theory is still good at these low energies
ifα(m)≪1.
If the particle mass is zero,α(μ) continues to increase at lower and lower
energies, and eventually perturbation theory breaks down.This is a signal
that the low-energy physics may be quite different from what we expect on
the basis of a perturbative analysis.
In the case ofφ^3 theory, we know what the correct low-energy physics
is: the perturbative ground state is unstable against tunneling through the
potential barrier, and there is no true ground state. Asymptotic freedom
is, in this case, a signal of this impending disaster.
Much more interesting is asymptotic freedom in a theory thatdoeshave
a true ground state, such as quantum chromodynamics. In thisexample,
the particle excitations are colorless hadrons, rather than the quarks and
gluons we would expect from examining the lagrangian.
If the sign of the beta function is positive, then the theory isinfrared
free. The coupling increases asμincreases, and, at sufficiently high en-
ergy, perturbation theory breaks down. On the other hand, the coupling
decreases as we go to lower energies. Once again, though, we should stop
this process atμ∼mif the particles have nonzero mass. Quantum elec-
trodynamics with massive electrons (but, of course, massless photons) is in
this category.
Still more complicated behaviors are possible if the beta function has
a zero at a nonzero value ofα. We briefly consider this case in the next
section.

Reference Notes
Minimal subtraction is treated in more detail inBrown,Collins, andRa-
mond I.

Problems
27.1) Suppose that we have a theory with

β(α) =b 1 α^2 +O(α^3 ), (27.27)
γm(α) =c 1 α+O(α^2 ). (27.28)
Neglecting the higher-order terms, show that
m(μ 2 ) =
[
α(μ 2 )
α(μ 1 )
]c 1 /b 1
m(μ 1 ). (27.29)
28: The Renormalization Group 178

28 The Renormalization Group (27)
Prerequisite: 27
In section 27 we introduced theMS renormalization scheme, and used the
fact that physical observables must be independent of the fake parameter
μto figure out how the lagrangian parametersmandgmust change with
μ. In this section we re-derive these results from a much more formal (but
calculationally simpler) point of view, and see how they extend to all or-
ders of perturbation theory. Equations that tells us how thelagrangian
parameters (and other objects that are not directly measurable, like cor-
relation functions) vary withμare collectively called the equations of the
renormalization group.
Let us recall the lagrangian of our theory, and write it in twodifferent
ways. Ind= 6−εdimensions, we have

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 +^16 Zgg ̃με/^2 φ^3 +Y φ (28.1)
and
L=−^12 ∂μφ 0 ∂μφ 0 −^12 m^20 φ^20 +^16 g 0 φ^30 +Y 0 φ 0. (28.2)

The fields and parameters in eq. (28.1) are therenormalizedfields and pa-
rameters. (And in particular, they are renormalized using theMS scheme,
withμ^2 = 4πe−γμ ̃^2 .) The fields and parameters in eq. (28.2) are thebare
fields and parameters. Comparing eqs. (28.1) and (28.2) gives us the rela-
tionships between them:

φ 0 (x) =Zφ^1 /^2 φ(x), (28.3)
m 0 =Zφ−^1 /^2 Zm^1 /^2 m , (28.4)
g 0 =Zφ−^3 /^2 Zggμ ̃ε/^2 , (28.5)
Y 0 =Zφ−^1 /^2 Y. (28.6)
Recall that, after using dimensional regularization, the infinities coming
from loop integrals take the form of inverse powers ofε= 6−d. In the
MS renormalization scheme, we choose theZ’s to cancel off these powers
of 1/ε, and nothing more. Therefore theZ’s can be written as

Zφ= 1 +
∑∞
n=1
an(α)
εn
, (28.7)
Zm= 1 +
∑∞
n=1
bn(α)
εn
, (28.8)
Zg= 1 +
∑∞
n=1
cn(α)
εn
, (28.9)
28: The Renormalization Group 179

whereα=g^2 /(4π)^3. Computing Π(k^2 ) andV 3 (k 1 ,k 2 ,k 3 ) in perturbation
theory in theMS scheme gives us Taylor series inαforan(α),bn(α), and
cn(α). So far we have found

a 1 (α) =−^16 α+O(α^2 ), (28.10)
b 1 (α) =−α+O(α^2 ), (28.11)
c 1 (α) =−α+O(α^2 ), (28.12)
and thatan(α),bn(α), andcn(α) are all at leastO(α^2 ) forn≥2.
Next we turn to the trick that we will employ to compute the beta
function forα, the anomalous dimension ofm, and other useful things.
This is the trick:bare fields and parameters must be independent ofμ.
Why is this so? Recall that we introducedμwhen we found that we had
to regularize the theory to avoid infinities in the loop integrals of Feynman
diagrams. We argued at the time (and ever since) that physical quantities
had to be independent ofμ. Thusμis not really a parameter of the theory,
but just a crutch that we had to introduce at an intermediate stage of the
calculation. In principle, the theory is completely specified by the values
of the bare parameters, and, if we were smart enough, we wouldbe able
to compute the exact scattering amplitudes in terms of them,without ever
introducingμ. The point is this: since the exact scattering amplitudes are
independent ofμ, the bare parameters must be as well.
Let us start withg 0. It is convenient to define

α 0 ≡g^20 /(4π)^3 =Zg^2 Z−φ^3 μ ̃εα , (28.13)
and also
G(α,ε)≡ln(Zg^2 Zφ−^3 ). (28.14)

From the general structure of eqs. (28.7) and (28.9), we have

G(α,ε) =
∑∞
n=1
Gn(α)
εn
, (28.15)
where, in particular,

G 1 (α) = 2c 1 (α)− 3 a 1 (α)
=−^32 α+O(α^2 ). (28.16)
The logarithm of eq. (28.13) can now be written as

lnα 0 =G(α,ε) + lnα+εln ̃μ. (28.17)
28: The Renormalization Group 180

Next, differentiate eq. (28.17) with respect to lnμ, and requireα 0 to be
independent of it:

0 =
d
dlnμ
lnα 0
=
∂G(α,ε)
∂α
dα
dlnμ
+
1
α
dα
dlnμ
+ε. (28.18)
Now regroup the terms, multiply byα, and use eq. (28.15) to get

0 =
(
1 +
αG′ 1 (α)
ε
+
αG′ 2 (α)
ε^2
+...
)
dα
dlnμ
+εα. (28.19)
Next we use some physical reasoning:dα/dlnμis the rate at whichα
must change to compensate for a small change in lnμ. If compensation is
possible at all, this rate should be finite in theε→0 limit. Therefore, in a
renormalizable theory, we should have

dα
dlnμ
=−εα+β(α). (28.20)
The first term,−εα, is fixed by matching theO(ε) terms in eq. (28.19). The
second term, the beta functionβ(α), is similarly determined by matching
theO(ε^0 ) terms; the result is

β(α) =α^2 G′ 1 (α). (28.21)
Terms that are higher-order in 1/εmust also cancel, and this determines
all the otherG′n(α)’s in terms ofG′ 1 (α). Thus, for example, cancellation
of theO(ε−^1 ) terms fixesG′ 2 (α) =αG′ 1 (α)^2. These relations among the
G′n(α)’s can of course be checked order by order in perturbation theory.
From eq. (28.21) and eq. (28.16), we find that the beta function is

β(α) =−^32 α^2 +O(α^3 ). (28.22)
Hearteningly, this is the same result we found in section 27 by requiring the
observed scattering cross section|T|^2 obsto be independent ofμ. However,
simply as a matter of practical calculation, it is much easier to compute
G 1 (α) than it is to compute|T|^2 obs.
Next consider the invariance ofm 0. We begin by defining

M(α,ε)≡ln(Zm^1 /^2 Z−φ^1 /^2 )
=
∑∞
n=1
Mn(α)
εn
. (28.23)
28: The Renormalization Group 181

From eqs. (28.10) and (28.12) we have

M 1 (α) =^12 b 1 (α)−^12 a 1 (α)
=− 125 α+O(α^2 ). (28.24)
Then, from eq. (28.4), we have

lnm 0 =M(α,ε) + lnm. (28.25)
Take the derivative with respect to lnμand requirem 0 to be unchanged:

0 =
d
dlnμ
lnm 0
=
∂M(α,ε)
∂α
dα
dlnμ
+
1
m
dm
dlnμ
.
=
∂M(α,ε)
∂α
(
−εα+β(α)
)
+
1
m
dm
dlnμ
. (28.26)
Rearranging, we find

1
m
dm
dlnμ
=
(
εα−β(α)
)∑∞
n=1
Mn′(α)
εn
=αM 1 ′(α) +... , (28.27)
where the ellipses stand for terms with powers of 1/ε. In a renormalizable
theory,dm/dlnμshould be finite in theε→0 limit, and so these terms
must actually all be zero. Therefore, the anomalous dimension of the mass,
defined via

γm(α)≡
1
m
dm
dlnμ
, (28.28)
is given by

γm(α) =αM 1 ′(α)
=− 125 α+O(α^2 ). (28.29)
Comfortingly, this is just what we found in section 27.
Let us now consider the propagator in theMS renormalization scheme,

∆ ̃(k^2 ) =i
∫
d^6 xeikx〈 0 |Tφ(x)φ(0)| 0 〉. (28.30)
The bare propagator,

∆ ̃ 0 (k^2 ) =i
∫
d^6 xeikx〈 0 |Tφ 0 (x)φ 0 (0)| 0 〉, (28.31)
28: The Renormalization Group 182

should be (by the now-familiar argument) independent ofμ. The bare and
renormalized propagators are related by

∆ ̃ 0 (k^2 ) =Zφ∆ ̃(k^2 ). (28.32)
Taking the logarithm and differentiating with respect to lnμ, we get

0 =
d
dlnμ
ln∆ ̃ 0 (k^2 )
=
dlnZφ
dlnμ
+
d
dlnμ
ln∆ ̃(k^2 )
=
dlnZφ
dlnμ
+
1
∆ ̃(k^2 )
(
∂
∂lnμ
+
dα
dlnμ
∂
∂α
+
dm
dlnμ
∂
∂m
)
∆ ̃(k^2 ).(28.33)
We can write

lnZφ=
a 1 (α)
ε
+
a 2 (α)−^12 a^21 (α)
ε^2
+.... (28.34)
Then we have

dlnZφ
dlnμ
=
∂lnZφ
∂α
dα
dlnμ
=
(
a′ 1 (α)
ε
+...
)(
−εα+β(α)
)
=−αa′ 1 (α) +... , (28.35)
where the ellipses in the last line stand for terms with powers of 1/ε. Since
∆ ̃(k^2 ) should vary smoothly withμin theε→0 limit, these must all be
zero. We then define theanomalous dimension of the field

γφ(α)≡
1
2
dlnZφ
dlnμ
. (28.36)
From eq. (28.35) we find

γφ(α) =−^12 αa′ 1 (α)
= + 121 α+O(α^2 ). (28.37)
Eq. (28.33) can now be written as

(
∂
∂lnμ
+β(α)
∂
∂α
+γm(α)m
∂
∂m
+ 2γφ(α)
)
∆ ̃(k^2 ) = 0 (28.38)
28: The Renormalization Group 183

in theε→0 limit. This is theCallan-Symanzik equationfor the propagator.
The Callan-Symanzik equation is most interesting in the massless limit,
and for a theory with a zero of the beta function at a nonzero value ofα.
So, let us suppose thatβ(α∗) = 0 for someα∗ 6 = 0. Then, forα=α∗and
m= 0, the Callan-Symanzik equation becomes
(
∂
∂lnμ

+ 2γφ(α∗)
)
∆ ̃(k^2 ) = 0. (28.39)
The solution is

∆ ̃(k^2 ) =C(α∗)
k^2
(
μ^2
k^2
)−γφ(α∗)
, (28.40)
whereC(α∗) is an integration constant. (We used the fact that ∆ ̃(k^2 )
has mass dimension−2 to get thek^2 dependence in addition to the μ
dependence.) Thus the naive scaling law ∆ ̃(k^2 ) ∼k−^2 is changed to
∆ ̃(k^2 )∼k−2[1−γφ(α∗)]. This has applications in the theory of critical phe-
nomena, which is beyond the scope of this book.

Reference Notes
The formal development of the renormalization group is explored in more
detail inBrown,Collins, andRamond I.

Problems
28.1) Considerφ^4 theory,

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 − 241 Zλλμ ̃εφ^4 , (28.41)
ind= 4−εdimensions. Compute the beta function toO(λ^2 ), the
anomalous dimension ofmtoO(λ), and the anomalous dimension of
φtoO(λ).
28.2) Repeat problem 28.1 for the theory of problem 9.3.

28.3) Consider the lagrangian density

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 +Y φ
−^12 Zχ∂μχ∂μχ−^12 ZMM^2 χ^2
+^16 Zggμ ̃ε/^2 φ^3 +^12 Zhh ̃με/^2 φχ^2 (28.42)
ind= 6−εdimensions, whereφandχare real scalar fields, andY
is adjusted to make〈 0 |φ(x)| 0 〉= 0. (Why is no such term needed for
χ?)
28: The Renormalization Group 184

a) Compute the one-loop contributions to each of theZ’s in theMS
renormalization scheme.
b) The bare couplings are related to the renormalized ones via
g 0 =Zφ−^3 /^2 Zgg ̃με/^2 , (28.43)
h 0 =Zφ−^1 Zχ−^1 /^2 Zhh ̃με/^2. (28.44)
Define
G(g,h,ε) =
∑∞
n=1Gn(g,h)ε
−n≡ln(Z− 3 / 2
φ Zg), (28.45)
H(g,h,ε) =
∑∞
n=1Hn(g,h)ε
−n≡ln(Z−^1
φ Z
− 1 / 2
χ Zh). (28.46)
By requiringg 0 andh 0 to be independent ofμ, and by assuming that
dg/dμanddh/dμare finite asε→0, show that
μ
dg
dμ
=−^12 εg+^12 g
(
g
∂G 1
∂g
+h
∂G 1
∂h
)
, (28.47)
μ
dh
dμ
=−^12 εh+^12 h
(
g
∂H 1
∂g
+h
∂H 1
∂h
)
. (28.48)

c) Use your results from part (a) to compute the beta functions
βg(g,h)≡limε→ 0 μdg/dμandβh(g,h)≡limε→ 0 μdh/dμ. You should
find terms of orderg^3 ,gh^2 , andh^3 inβg, and terms of orderg^2 h,gh^2 ,
andh^3 inβh.
d) Without loss of generality, we can choosegto be positive;hcan
then be positive or negative, and the difference is physically signifi-
cant. (You should understand why this is true.) For what numerical
range(s) ofh/gareβgandβh/hboth negative? Why is this an inter-
esting question?
29: Effective Field Theory 185

29 Effective Field Theory (28)
Prerequisite: 28
So far we have been discussing only renormalizable theories. In this section,
we investigate what meaning can be assigned to nonrenormalizable theories,
following an approach pioneered by Ken Wilson.
We will begin by analyzing a renormalizable theory from a newpoint
of view. Consider, as an example,φ^4 theory in four spacetime dimensions:

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 phφ^2 − 241 Zλλphφ^4. (29.1)
(This example is actually problematic, because this theoryistrivial, a tech-
nical term that we will exlain later. For now we proceed with aperturbative
analysis.) We take the renormalizingZfactors to be defined in an on-shell
scheme, and have emphasized this by writing the particle mass asmphand
the coupling constant asλph. We defineλphas the value of the exact 1PI
four-point vertex with zero external four-momenta:

λph≡V 4 (0, 0 , 0 ,0). (29.2)
The path integral is given by

Z(J) =
∫
Dφ eiS+i
∫
Jφ, (29.3)
whereS=

∫
d^4 xLand
∫
Jφis short for
∫
d^4 xJφ.
Our first step in analyzing this theory will be to perform the Wick
rotation (applied to loop integrals in section 14) directlyon the action. We
define a euclidean timeτ≡it. Then we have

Z(J) =
∫
Dφ e−SE−
∫
Jφ, (29.4)
whereSE=

∫
d^4 xLE,d^4 x=d^3 xdτ,
LE=^12 Zφ∂μφ∂μφ+^12 Zmm^2 phφ^2 + 241 Zλλphφ^4 , (29.5)
and
∂μφ∂μφ= (∂φ/∂τ)^2 + (∇φ)^2. (29.6)

Note that each term inSEis always positive (or zero) for any field configu-
rationφ(x). This is the advantage of working in euclidean space: eq. (29.4),
theeuclidean path integral, is strongly damped (rather than rapidly oscil-
lating) at large values of the field and/or its derivatives, and this makes its
convergence properties more obvious.

29: Effective Field Theory 186

Next, we Fourier transform to (euclidean) momentum space via
φ(x) =
∫
d^4 k
(2π)^4
eikxφ ̃(k). (29.7)
The euclidean action becomes

SE=
1
2
∫
d^4 k
(2π)^4
φ ̃(−k)
(
Zφk^2 +Zmm^2 ph
)
φ ̃(k)
+
1
24
Zλλph
∫
d^4 k 1
(2π)^4
...
d^4 k 4
(2π)^4
(2π)^4 δ^4 (k 1 +k 2 +k 3 +k 4 )
×φ ̃(k 1 )φ ̃(k 2 )φ ̃(k 3 )φ ̃(k 4 ). (29.8)
Note thatk^2 =k^2 +k^2 τ≥0.
We now introduce anultraviolet cutoffΛ. It should be much larger than
the particle massmph, or any other energy scale of practical interest. Then
we perform the path integral over allφ ̃(k) with|k|>Λ. We also take
J ̃(k) = 0 for|k|>Λ. Then we find

Z(J) =
∫
Dφ|k|<Λe−Seff(φ;Λ)−
∫
Jφ, (29.9)
where
e−Seff(φ;Λ)=

∫
Dφ|k|>Λe−SE(φ). (29.10)
Seff(φ; Λ) is called theWilsonian effective action. We can write the corre-
sponding lagrangian density as

Leff(φ; Λ) =^12 Z(Λ)∂μφ∂μφ+^12 m^2 (Λ)φ^2 + 241 λ(Λ)φ^4
+
∑
d≥ 6
∑
i
cd,i(Λ)Od,i, (29.11)
where the Fourier components ofφ(x) are now cut off at|k|>Λ:

φ(x) =
∫Λ
0
d^4 k
(2π)^4
eikxφ ̃(k). (29.12)
The operatorsOd,iin eq. (29.11) consist of all terms that have mass dimen-
siond≥6 and that are even underφ↔−φ;iis an index that distinguishes
operators of the same dimension that are inequivalent afterintegrations by
parts of any derivatives that act on the fields. (The operators must be even
underφ↔ −φin order to respect theφ↔ −φsymmetry of the original
lagrangian.)
The coefficientsZ(Λ),m^2 (Λ),λ(Λ), andcd,i(Λ) in eq. (29.11) are all
finitefunctions of Λ. This is established by the following argument. We can

29: Effective Field Theory 187

.

.
.
Figure 29.1: A one-loop 1PI diagram with 2nexternal lines. Each external
line represents a field with|k|<Λ. The internal (dashed) line represents a
field with|k|>Λ.

differentiate eq. (29.9) with respect toJ(x) to compute correlation functions
of the renormalized fieldφ(x), and correlation functions of renormalized
fields are finite. Using eq. (29.9), we can compute these correlation functions
as a series of Feynman diagrams, with Feynman rules based onLeff. These
rules include an ultraviolet cutoff Λ on the loop momenta, since the fields
with higher momenta have already beenintegrated out. Thus all of the
loop integrals in these diagrams are finite. Therefore the other parameters
that enter the diagrams—Z(Λ),m^2 (Λ),λ(Λ), andcd,i(Λ)—must be finite
as well, in order to end up with finite correlation functions.
To compute these parameters, we can think of eq. (29.8) as theaction
for two kinds of fields, those with|k|<Λ and those with|k|>Λ. Then
we draw all 1PI diagrams with external lines for|k|<Λ fields only. For
λph≪1, the dominant contribution tocd,i(Λ) for an operatorOd,iwith 2n
fields andd− 2 nderivatives is then given by a one-loop diagram with 2n
external lines (representing|k|<Λ fields),nvertices, and a|k|>Λ field
circulating in the loop; see fig. (29.1).
The simplest case to consider isO 2 n, 1 ≡φ^2 n. With 2nexternal lines,
there are (2n)! ways of assigning the external momenta to the lines, but
2 n×n×2 of these give the same diagram: 2nfor exchanging the two external
lines that meet at any one vertex;nfor rotations of the diagram; and 2
for reflection of the diagram. Since there are no derivativeson the external
fields, we can set all of the external momenta to zero; then all(2n)!/(2n 2 n)
diagrams have the same value. With a euclidean action, each internal line
contributes a factor of 1/(k^2 +m^2 ph), and each vertex contributes a factor
of−Zλλph=−λph+O(λ^2 ph). The vertex factor associated with the term

29: Effective Field Theory 188

c 2 n, 1 (Λ)φ^2 ninLeffis−(2n)!c 2 n, 1 (Λ). Thus we have

−(2n)!c 2 n, 1 (Λ) =
(−λph)n(2n)!
2 n 2 n
∫∞
Λ
d^4 k
(2π)^4
(
1
k^2 +m^2 ph
)n
+O(λnph+1). (29.13)
For 2n≥6, the integral converges, and we find

c 2 n, 1 (Λ) =−
(−λph/2)n
32 π^2 n(n−2)
1
Λ^2 n−^4
+O(λnph+1). (29.14)
We have taken Λ≫mph, and dropped terms down by powers ofmph/Λ.
For 2n= 4, we have to include the tree-level vertex; in this case, we
have

−λ(Λ) =−Zλλph+
3
2
(−λph)^2
∫∞
Λ
d^4 k
(2π)^4
(
1
k^2 +m^2 ph
) 2
+O(λ^3 ph). (29.15)
This integral diverges. To evaluate it, we note that the one-loop contribu-
tion to the exact four-point vertex is given by thesamediagram, but with
fields ofallmomenta circulating in the loop. Thus we have

−V 4 (0, 0 , 0 ,0) =−Zλλph+
3
2
(−λph)^2
∫∞
0
d^4 k
(2π)^4
(
1
k^2 +m^2 ph
) 2
+O(λ^3 ph). (29.16)
Then, usingV 4 (0, 0 , 0 ,0) =λphand subtracting eq. (29.15) from eq. (29.16),
we get

−λph+λ(Λ) =
3
2
(−λph)^2
∫Λ
0
d^4 k
(2π)^4
(
1
k^2 +m^2 ph
) 2
+O(λ^3 ph). (29.17)
Evaluating the (now finite!) integral and rearranging, we have

λ(Λ) =λph+
3
16 π^2
λ^2 ph
[
ln(Λ/mph)−^12
]
+O(λ^3 ph). (29.18)
Note that this result has the problem of alarge log; the second term is
smaller than the first only ifλphln(Λ/mph)≪1. To cure this problem, we
must change the renormalization scheme. We will take up thisissue shortly,
but first let us examine the case of two external lines while continuing to
use the on-shell scheme.

29: Effective Field Theory 189

For the case of two external lines, the one-loop diagram has just one
vertex, and by momentum conservation, the loop integral is completely
indepedent of the external momentum. This implies that the one-loop
contribution toZ(Λ) vanishes, and so we have

Z(Λ) = 1 +O(λ^2 ph). (29.19)
The one-loop diagram does, however, give a nonzero contribution tom^2 (Λ);
after including the tree-level term, we find

−m^2 (Λ) =−Zmm^2 ph+
1
2
(−λph)
∫∞
Λ
d^4 k
(2π)^4
1
k^2 +m^2 ph
+O(λ^2 ph). (29.20)
This integral diverges. To evaluate it, recall that the one-loop contribution
to the exact particle mass-squared is given by thesamediagram, but with
fields ofallmomenta circulating in the loop. Thus we have

−m^2 ph=−Zmm^2 ph+
1
2
(−λph)
∫∞
0
d^4 k
(2π)^4
1
k^2 +m^2 ph
+O(λ^2 ph). (29.21)
Then, subtracting eq. (29.20) from eq. (29.21), we get

−m^2 ph+m^2 (Λ) =
1
2
(−λph)
∫Λ
0
d^4 k
(2π)^4
1
k^2 +m^2 ph
+O(λ^2 ph). (29.22)
Evaluating the (now finite!) integral and rearranging, we have

m^2 (Λ) =m^2 ph−
λph
16 π^2
[
Λ^2 −m^2 phln(Λ^2 /m^2 ph)
]
+O(λ^2 ph). (29.23)
We see that we now have an even worse situation than we did withthe
large log inλ(Λ): the correction term isquadratically divergent.
As already noted, to fix these problems we must change the renormal-
ization scheme. In the context of an effective action with a specific value of
the cutoff Λ 0 , there is a simple way to do so: we simply treat this effective
action as the fundamental starting point, withZ(Λ 0 ),m^2 (Λ 0 ),λ(Λ 0 ), and
cd,i(Λ 0 ) as input parameters. We then see what physics emerges at energy
scales well below Λ 0. We can setZ(Λ 0 ) = 1, with the understanding that
the field no longer has the LSZ normalization (and that we willhave to
correct the LSZ formula to account for this). We will also assume that
the parametersλ(Λ 0 ),m^2 (Λ 0 ), andcd,i(Λ 0 ) are all small when measured in
units of the cutoff:

λ(Λ 0 )≪ 1 , (29.24)
|m^2 (Λ 0 )| ≪Λ^20 , (29.25)
cd,i(Λ 0 )≪Λ− 0 (d−4). (29.26)
29: Effective Field Theory 190

The proposal to treat the effective action as the fundamentalstarting
point may not seem very appealing. For one thing, we now have an infinite
number of parameters to specify, rather than two! Also, we now have an
explicit cutoff in place, rather than trying to have a theory that works at
all energy scales.
On the other hand, it may well be that quantum field theory doesnot
work at arbitrarily high energies. For example, quantum fluctuations in
spacetime itself should become important above thePlanck scale, which is
given by the inverse square root of Newton’s constant, and has a numerical
value of∼ 1019 GeV (compared to, say, the proton mass, which is∼1 GeV).
So, let us leave the cutoff Λ 0 in place for now. We will then make a two-
pronged analysis. First, we will see what happens at much lower energies.
Then, we will see what happens if we try to take the limit Λ 0 →∞.
We begin by examining lower energies. To make things more tractable,
we will set
cd,i(Λ 0 ) = 0 ; (29.27)

later we will examine the effects of a more general choice.
A nice way to see what happens at lower energies is to integrate out some
more high-energy degrees of freedom. Let us, then, perform the functional
integral over Fourier modesφ ̃(k) with Λ<|k|<Λ 0 ; we have

e−Seff(φ;Λ)=
∫
DφΛ<|k|<Λ 0 e−Seff(φ;Λ^0 ). (29.28)
We can do this calculation in perturbation theory, mimicking the procedure
that we used earlier. We find

m^2 (Λ) =m^2 (Λ 0 ) +
1
2
λ(Λ 0 )
∫Λ 0
Λ
d^4 k
(2π)^4
1
k^2 +m^2 (Λ 0 )
+... , (29.29)
λ(Λ) =λ(Λ 0 )−
3
2
λ^2 (Λ 0 )
∫Λ 0
Λ
d^4 k
(2π)^4
(
1
k^2 +m^2 (Λ 0 )
) 2
+... , (29.30)
c 2 n, 1 (Λ) =−
(−1)n
2 n 2 n
λn(Λ 0 )
∫Λ 0
Λ
d^4 k
(2π)^4
(
1
k^2 +m^2 (Λ 0 )
)n
+... , (29.31)
where the ellipses stand for higher-order corrections. ForΛ not too much
less than Λ 0 (and, in particular, for|m^2 (Λ 0 )|≪Λ^2 ), we find

m^2 (Λ) =m^2 (Λ 0 ) +
1
16 π^2
λ(Λ 0 )
(
Λ^20 −Λ^2
)
+... , (29.32)
λ(Λ) =λ(Λ 0 )−
3
16 π^2
λ^2 (Λ 0 ) ln
Λ 0
Λ
+... , (29.33)
c 2 n, 1 (Λ) =−
(−1)n
32 π^22 nn(n−2)
λn(Λ 0 )
(
1
Λ^2 n−^4
−
1
Λ^20 n−^4
)
+.... (29.34)
29: Effective Field Theory 191

Figure 29.2: A one-loop contribution to theφ^4 vertex for fields with|k|<Λ.
The internal (dashed) line represents a field with|k|>Λ.

We see from this that the corrections tom^2 (Λ), which is the only coefficient
with positive mass dimension, are dominated by contributions from the
high end of the integral. On the other hand, the corrections tocd,i(Λ),
coefficients with negative mass dimension, are dominated by contributions
from thelow end of the integral. And the corrections toλ(Λ), which is
dimensionless, come equally from all portions of the range of integration.
For thecd,i(Λ), this means that their starting values at Λ 0 were not
very important, as long as eq. (29.26) is obeyed. Nonzero starting values
would contribute another term of order 1/Λ^20 n−^4 toc 2 n, 1 (Λ), but all such
terms are less important than the one of order 1/Λ^2 n−^4 that comes from
doing the integral down to|k|= Λ.
Similarly, nonzero values ofcd,i(Λ 0 ) would make subdominant contri-
butions toλ(Λ). As an example, consider the contribution of the diagram
in fig. (29.2). Ignoring numerical factors, the vertex factor isc 6 , 1 (Λ 0 ), and
the loop integral is the same as the one that enters intom^2 (Λ); it yields a
factor of Λ^20 −Λ^2 ∼Λ^20. Thus the contribution of this diagram toλ(Λ) is
of orderc 6 , 1 (Λ 0 )Λ^20. This is a pure number that, according to eq. (29.26),
is small. This contribution is missing the logarithmic enhancement factor
ln(Λ 0 /Λ) that we see in eq. (29.33).
On the other hand, form^2 (Λ), there are infinitely many contributions of
order Λ^20 whencd,i(Λ 0 ) 6 = 0. These must add up to givem^2 (Λ) a value that
is much smaller. Indeed, we want to continue the process downto lower
and lower values of Λ, withm^2 (Λ) dropping until it becomes of orderm^2 ph
at Λ∼mph. For this to happen, there must be very precise cancellations
among all the terms of order Λ^20 that contribute tom^2 (Λ). In some sense, it
is more “natural” to havem^2 ph∼λ(Λ 0 )Λ^20 , rather than to arrange for these
very precise cancellations. This philosophical issue is called thefine-tuning
problem, and it generically arises in theories with spin-zero fields.
In theories with higher-spin fields only, the action typically has more

29: Effective Field Theory 192

symmetry when these fields are massless, and this typically prevents diver-
gences that are worse than logarithmic. These theories are said to betech-
nically natural, while theories with spin-zero fields (with physical masses
well below the cutoff) generally are not. (The only exceptions are theories
wheresupersymmetryrelates spin-zero and spin-one-half fields; the spin-
zero fields then inherent the technical naturalness of theirspin-one-half
partners.) For now, inφ^4 theory, we will simply accept the necessity of
fine-tuning in order to havemph≪Λ.
Returning to eqs. (29.32–29.34), we can recast them as differential equa-
tions that tell us how these parameters change with the vauleof the cutoff
Λ. In particular, let us do this forλ(Λ). We take the derivative of eq. (29.33)
with respect to Λ, multiply by Λ, and then set Λ 0 = Λ to get

d
dln Λ
λ(Λ) =
3
16 π^2
λ^2 (Λ) +.... (29.35)
Notice that the right-hand side of eq. (29.33) is apparentlythe same as the
beta functionβ(λ)≡dλ/dlnμthat we calculated in problem 28.1, where
it represented the rate of change in theMS parameterλthat was need to
compensate for a change in theMS renormalization scaleμ. Eq. (29.33)
gives us a new physical interpretation of the beta function:it is the rate of
change in the coefficient of theφ^4 term in the effective action as we vary
the ultraviolet cutoff in that action.
Actually, though, there is a technical detail: it is reallyZ(Λ)−^2 λ(Λ)
that is most closely analogous to theMS parameterλ. This is because, if
we rescaleφso that it has a canonical kinetic term of^12 ∂μφ∂μφ, then the
coefficient of theφ^4 term isZ(Λ)−^2 λ(Λ). SinceZ(Λ) = 1 +O(λ^2 (Λ)), this
has no effect at the one-loop level, but it does matter at two loops. We
can account for the effect of thiswave function renormalization(in all the
couplings) by writing, instead of eq. (29.11),

Leff(φ; Λ) =^12 Z(Λ)∂μφ∂μφ+^12 Z(Λ)m^2 (Λ)φ^2 + 241 Z^2 (Λ)λ(Λ)φ^4
+
∑
d≥ 6
∑
i
Znd,i/^2 (Λ)cd,i(Λ)Od,i, (29.36)
wherend,iis the number of fields in the operator Od,i. Now the beta
function forλis universal up through two loops; see problem 29.1. At
three and higher loops, differences with theMS beta function can arise,
due to the different underlying definitions of the couplingλin the cutoff
scheme and theMS scheme.
We now have the overall picture of Wilson’s approach to quantum field
theory. First, define a quantum field theory via an action withan explicit

29: Effective Field Theory 193

momentum cutoff in place.^1 Then, lower the cutoff by integrating out
higher-momentum degrees of freedom. As a result, the coefficients in the
effective action will change. If the field theory is weakly coupled—which in
practice means eqs. (29.24–29.26) are obeyed—then the coefficients of the
operators with negative mass dimension will start to take onthe values
we would have computed for them in perturbation theory, regardless of
their precise initial values. If we continuously rescale the fields to have
canonical kinetic terms, then the dimensionless coupling constant(s) will
change according to their beta functions. The final results,at an energy
scaleEwell below the initial cutoff Λ 0 , are the same as we would predict
via renormalized perturbation theory, up to small corrections by powers of
E/Λ 0.
The advantage of the Wilson scheme is that it gives a nonperturbative
definition of the theory which is applicable even if the theory isnotweakly
coupled. With a spacetime lattice providing the cutoff, other techniques
(typically requiring large-scale computer calculations)can be brought to
bear on strongly-coupled theories.
The Wilson scheme also allows us to give physical meaning to nonrenor-
malizable theories. Given an action for a nonrenormalizable theory, we can
regard it as an effective action. We should then impose a momentum cutoff
Λ 0 , where Λ 0 can be defined by saying that the coefficient of every operator
Oiwith mass dimensionDi>4 is given byci/ΛD 0 i−^4 withci≤1. Then
we can use this theory for physics at energies below Λ 0. At energiesEfar
below Λ 0 , the effective theory will look like a renormalizable one, upto
corrections by powers ofE/Λ 0. (This renormalizable theory might simply
be a free-field theory withnointeractions, or no theory at all if there are
no particles with physical masses well below Λ 0 .)
We now turn to the final issue: can we remove the cutoff completely?
Returning to the example of φ^4 theory, let us suppose that we are
somehow able to compute the exact beta function. Then we can integrate
the renormalization-group equationdλ/dln Λ =β(λ) from Λ =mph to
Λ = Λ 0 to get ∫
λ(Λ 0 )
λ(mph)

dλ
β(λ)
= ln
Λ 0
mph
. (29.37)
We would like to take the limit Λ 0 →∞. Obviously, the right-hand side of
eq. (29.37) becomes infinite in this limit, and so the left-hand side must as
well.
However, it may not. Recall that, for smallλ,β(λ) is positive, and it

(^1) This can be done in various ways: for example, we could replace continuous spacetime
with a discretelatticeof points withlattice spacinga; then there is an effective largest
momentum of order 1/a.

29: Effective Field Theory 194

increases faster thanλ. If this is true for allλ, then the left-hand side of
eq. (29.37) will approach a fixed, finite value as we take the upper limit of
integration to infinity. This yields a maximum possible value for the initial
cutoff, given by

ln
Λmax
mph
≡
∫∞
λ(mph)
dλ
β(λ)
. (29.38)
If we approximate the exact beta function with its leading term, 3λ^2 / 16 π^2 ,
and use the leading term in eq. (29.18) to getλ(mph) =λph, then we find

Λmax≃mphe^16 π
(^2) / 3 λph

. (29.39)

The existence of a maximum possible value for the cutoff meansthat we
cannot take the limit as the cutoff goes to infinity; wemustuse an effective
action with a cutoff as our starting point. If we insist on taking the cutoff
to infinity, then the only possible value ofλphisλph= 0. Thus,φ^4 theory
istrivialin the limit of infinite cutoff: there are no interactions. (There is
much evidence for this, but as yet no rigorous proof. The sameis true of
quantum electrodynamics, as was first conjectured by Landau; in this case,
Λmaxis known as the location of theLandau pole.)
However, the cutoffcanbe removed if the beta function grows no faster
thanλat largeλ; then the left-hand side of eq. (29.37) would diverge as we
take the upper limit of integration to infinity. Or,β(λ) could drop to zero
(and then become negative) at some finite valueλ∗. Then, ifλph< λ∗, the
left-hand side of eq. (29.37) would diverge as the upper limit of integration
approachesλ∗. In this case, the effective coupling at higher and higher
energies would remain fixed atλ∗, andλ=λ∗is called anultravioldet fixed
pointof the renormalization group.
If the beta function is negative forλ=λ(mph), the theory is said to
beasymptotically free, andλ(Λ)decreasesas the cutoff is increased. In
this case, there is no barrier to taking the limit Λ→ ∞. In four space-
time dimensions, the only asymptotically free theories arenonabelian gauge
theories; see section 69.

Reference Notes
Effective field theory is discussed inGeorgi,Peskin & Schroeder, andWein-
berg I. An introduction to lattice theory can be found inSmit.

Problems
29.1) Consider a theory with a single dimensionless couplinggwhose beta
function takes the formβ(g) =b 1 g^2 +b 2 g^3 +.... Now consider a
new definition of the coupling of the form ̃g=g+c 2 g^2 +....

29: Effective Field Theory 195

a) Show thatβ( ̃g) =b 1 ̃g^2 +b 2 ̃g^3 +....
b) Generalize this result to the case of multiple dimensionless cou-
plings.
29.2) Considerφ^3 theory in six euclidean spacetime dimensions, with a
cutoff Λ 0 and lagrangian

L=^12 Z(Λ 0 )∂μφ∂μφ+^16 Z^3 /^2 (Λ 0 )g(Λ 0 )φ^3. (29.40)
We assume that we have fine-tuned to keepm^2 (Λ)≪Λ^2 , and so we
neglect the mass term.
a) Show that
Z(Λ) =Z(Λ 0 )
(
1 −
1
2
g^2 (Λ 0 )
d
dk^2
[∫
Λ 0
Λ
d^6 ℓ
(2π)^6
1
(k+ℓ)^2 ℓ^2
]
k^2 =0
+...
)
,
g(Λ) =
Z^3 /^2 (Λ 0 )
Z^3 /^2 (Λ)
g(Λ 0 )
(
1 +g^2 (Λ 0 )
∫Λ 0
Λ
d^6 ℓ
(2π)^6
1
(ℓ^2 )^3
+...
)
.
Hint: note that the tree-level propagator is∆( ̃ k) = [Z(Λ 0 )k^2 ]−^1.
b) Use your results to compute the beta function
β(g(Λ))≡
d
dln Λ
g(Λ), (29.41)
and compare with the result in section 27.
30: Spontaneous Symmetry Breaking 196

30 Spontaneous Symmetry Breaking (21)
Prerequisite: 21
Considerφ^4 theory, whereφis a real scalar field with lagrangian

L=−^12 ∂μφ∂μφ−^12 m^2 φ^2 − 241 λφ^4. (30.1)
As we discussed in section 23, this theory has a Z 2 symmetry: Lis invari-
ant underφ(x)→ −φ(x), and we can define a unitary operatorZ that
implements this:
Z−^1 φ(x)Z=−φ(x). (30.2)

We also haveZ^2 = 1, and soZ−^1 =Z. Since unitarity impliesZ−^1 =Z†,
this makesZhermitian as well as unitary.
Now suppose that the parameterm^2 is, in spite of its name, negative
rather than positive. We can writeLin the form

L=−^12 ∂μφ∂μφ−V(φ), (30.3)
where the potential is

V(φ) =^12 m^2 φ^2 + 241 λφ^4
= 241 λ(φ^2 −v^2 )^2 − 241 λv^4. (30.4)
In the second line, we have defined

v≡+(6|m^2 |/λ)^1 /^2. (30.5)
We can (and will) drop the last, constant, term in eq. (30.4).
From eq. (30.4) it is clear that there are two classical field configurations
that minimize the energy:φ(x) = +vandφ(x) =−v. This is in contrast
to the usual case of positivem^2 , for which the minimum-energy classical
field configuration isφ(x) = 0.
We can expect that the quantum theory will follow suit. Form^2 <0,
there will be two ground states,|0+〉and| 0 −〉, with the property that

〈0+|φ(x)|0+〉= +v ,
〈 0 −|φ(x)| 0 −〉=−v , (30.6)
up to quantum corrections from loop diagrams that we will treat in detail
in section 30. These two ground states are exchanged by the operatorZ,

Z|0+〉=| 0 −〉, (30.7)
and they are orthogonal:〈0+| 0 −〉= 0.

30: Spontaneous Symmetry Breaking 197

This last claim requires some comment. Consider a similar problem in
quantum mechanics,

H=^12 p^2 + 241 λ(x^2 −v^2 )^2. (30.8)
There are two approximate ground states in this case, specified by the
approximate wave functions

ψ±(x) =〈x| 0 ±〉∼exp[−ω(x∓v)^2 /2], (30.9)
whereω= (λv^2 /3)^1 /^2 is the frequency of small oscillations about the mini-
mum. However, the true ground state is a symmetric linear combination of
these. The antisymmetric linear combination has a slightlyhigher energy,
due to the effects of quantum tunneling.
We can regard a field theory as an infinite set of oscillators, one for each
point in space, each with a hamiltonian like eq. (30.8), and coupled together
by the (∇φ)^2 term in the field-theory hamiltonian. There is a tunneling
amplitude for each oscillator, but to turn the field-theoretic state|0+〉into
| 0 −〉,allthe oscillators have to tunnel, and so the tunneling amplitude gets
raised to the power of the number of oscillators, that is, to the power of
infinity (more precisely, to a power that scales like the volume of space).
Therefore, in the limit of infinite volume,〈0+| 0 −〉vanishes.
Thus we can pick either|0+〉or| 0 −〉to use as the ground state. Let
us choose|0+〉. Then we can define a shifted field,

ρ(x) =φ(x)−v , (30.10)
which obeys〈0+|ρ(x)|0+〉= 0. (We must still worry about loop corrections,
which we will do at the end of this section.) The potential becomes

V(φ) = 241 λ[(ρ+v)^2 −v^2 ]^2
=^16 λv^2 ρ^2 +^16 λvρ^3 + 241 λρ^4 , (30.11)
and so the lagrangian is now

L=−^12 ∂μρ∂μρ−^16 λv^2 ρ^2 −^16 λvρ^3 − 241 λρ^4. (30.12)
We see that the coefficient of theρ^2 term is^16 λv^2 =|m^2 |. This coefficient
should be identified as^12 m^2 ρ, wheremρis the mass of the correspondingρ
particle. Also, we see that the shifted field now has a cubic aswell as a
quartic interaction.
Eq. (30.12) specifies a perfectly sensible, renormalizablequantum field
theory, but it no longer has an obvious Z 2 symmetry. We say that the Z 2
symmetry isspontaneously broken.

30: Spontaneous Symmetry Breaking 198

This leads to a question about renormalization. If we include renormal-
izingZfactors in the original lagrangian, we get

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 − 241 Zλλφ^4. (30.13)
For positivem^2 , these threeZfactors are sufficient to absorb infinities for
d≤4, where the mass dimension ofλis positive or zero. On the other
hand, looking at the lagrangian for negativem^2 after the shift, eq. (30.12),
we would seem to need an extraZfactor for theρ^3 term. Also, once we
have aρ^3 term, we would expect to need to add aρterm to cancel tadpoles.
So, the question is, are the original threeZfactors sufficient to absorb all
the divergences in the Feynman diagrams derived from eq. (30.13)?
The answer is yes. To see why, consider the quantum action (introduced
in section 21)

Γ(φ) =
1
2
∫ d (^4) k
(2π)^4
φ ̃(−k)
(
k^2 +m^2 −Π(k^2 )
)
φ ̃(k)

+
∑∞
n=3
1
n!
∫ d (^4) k
1
(2π)^4

...
d^4 kn
(2π)^4
(2π)^4 δ^4 (k 1 +...+kn)
×Vn(k 1 ,...,kn)φ ̃(k 1 )...φ ̃(kn), (30.14)
computed withm^2 >0. The ingredients of Γ(φ)—the self-energy Π(k^2 )
and the exact 1PI verticesVn—are all made finite and well-defined (in,
say, theMS renormalization scheme) by adjusting the threeZ factors in
eq. (30.13). Furthermore, form^2 >0, the quantum action inherits the Z 2
symmetry of the classical action. To see this directly, we note thatVn
must zero for oddn, simply because there is no way to draw a 1PI diagram
with an odd number of external lines using only a four-point vertex. Thus
Γ(φ) also has the Z 2 symmetry. This is a simple example of a more general
result that we proved in problem 21.2: the quantum action inherits any
linear symmetry of the classical action, provided that it isalso a symmetry
of the integration measureDφ. (Linearmeans that the transformed fields
are linear functions of the original ones.) The integrationmeasure is almost
always invariant; when it is not, the symmetry is said to beanomalous. We
will meet an anomalous symmetry in section 75.
Once we have computed the quantum action form^2 >0, we can go
ahead and consider the case ofm^2 <0. Recall from section 21 that the
quantum equation of motion in the presence of a source isδΓ/δφ(x) =
−J(x), and that the solution of this equation is also the vacuum expectation
value ofφ(x). Now setJ(x) = 0, and look for a translationally invariant
(that is, constant) solution φ(x) = v. If there is more than one such
solution, we want the one(s) with the lowest energy. This is equivalent to

30: Spontaneous Symmetry Breaking 199

minimizing the quantum potentialU(φ), where

Γ(φ) =
∫
d^4 x
[
−U(φ)−^12 Z(φ)∂μφ∂μφ+...
]
, (30.15)
and the ellipses stand for terms with more derivatives. In a weakly coupled
theory, we can expect the loop-corrected potentialU(φ) to be qualitatively
similar to the classical potentialV(φ). Therefore, form^2 <0, we expect
that there are two minima ofU(φ) with equal energy, located atφ(x) =±v,
wherev=〈 0 |φ(x)| 0 〉is the exact vacuum expectation value of the field.
Thus we have a description of spontaneous symmetry breakingin the
quantum theory based on the quantum action, and the quantum action
is made finite by adjusting only the threeZ factors that appear in the
original, symmetric form of the lagrangian.
In the next section, we will see how this works in explicit calculations.

31: Broken Symmetry and Loop Corrections 200

31 Broken Symmetry and Loop Corrections (30)
Prerequisite: 30
Considerφ^4 theory, whereφis a real scalar field with lagrangian

L=−^12 Zφ∂μφ∂μφ−^12 Zmm^2 φ^2 − 241 Zλλφ^4. (31.1)
Ind= 4 spacetime dimensions, the couplingλis dimensionless.
We begin by considering the casem^2 >0, where the Z 2 symmetry ofL
underφ→ −φis manifest. We wish to compute the three renormalizing
Zfactors. We work ind= 4−εdimensions, and takeλ→λμ ̃ε(where ̃μ
has dimensions of mass) so thatλremains dimensionless.
The propagator correction Π(k^2 ) is given by the diagrams of fig. (31.1),
which yield

iΠ(k^2 ) =^12 (−iλμ ̃ε)^1 i∆(0) ̃ −i(Ak^2 +Bm^2 ), (31.2)
whereA=Zφ−1 andB=Zm−1, and

∆(0) = ̃
∫ ddℓ
(2π)d
1
ℓ^2 +m^2
. (31.3)
Using the usual bag of tricks from section 14, we find

μ ̃ε∆(0) = ̃
−i
(4π)^2
[
2
ε
+ 1 + ln(μ^2 /m^2 )
]
m^2 , (31.4)
whereμ^2 = 4πe−γμ ̃^2. Thus

Π(k^2 ) =
λ
2(4π)^2
[
2
ε
+ 1 + ln(μ^2 /m^2 )
]
m^2 −Ak^2 −Bm^2. (31.5)
From eq. (31.5) we see that we must have

A=O(λ^2 ), (31.6)
B=
λ
16 π^2
(
1
ε
+κB
)
+O(λ^2 ), (31.7)
whereκB is a finite constant (that may depend onμ). In theMS renor-
malization scheme, we takeκB = 0, but we will leave κB arbitrary for
now.
Next we turn to the vertex correction, given by the diagram offig. (31.2),
plus two others withk 2 ↔k 3 andk 2 ↔k 4 ; all momenta are treated as
incoming. We have

iV 4 (k 1 ,k 2 ,k 3 ,k 4 ) =−iZλλ+^12 (−iλ)^2
(
1
i
) 2 [
iF(−s) +iF(−t) +iF(−u)
]
+O(λ^3 ). (31.8)
31: Broken Symmetry and Loop Corrections 201

k k

l

k k

Figure 31.1:O(λ) corrections to Π(k^2 ).
k
k 4
l
l + k + k (^12)
k 1
k 2
3
Figure 31.2: TheO(λ^2 ) correction to V 4 (k 1 ,k 2 ,k 3 ,k 4 ). Two other dia-
grams, obtained from this one viak 2 ↔k 3 andk 2 ↔k 4 , also contribute.
Here we have defineds=−(k 1 +k 2 )^2 ,t=−(k 1 +k 3 )^2 ,u=−(k 1 +k 4 )^2 ,
and
iF(k^2 )≡μ ̃ε
∫ ddℓ
(2π)d

1
((ℓ+k)^2 +m^2 )(ℓ^2 +m^2 )
=
i
16 π^2
[
2
ε
+
∫ 1
0
dxln(μ^2 /D)
]
, (31.9)
whereD=x(1−x)k^2 +m^2. SettingZλ= 1 +Cin eq. (31.8), we see that
we need

C=
3 λ
16 π^2
(
1
ε
+κC
)
+O(λ^2 ), (31.10)
whereκCis a finite constant.
We may as well pause to compute the beta function,β(λ) =dλ/dlnμ,
where the derivative is taken with the bare couplingλ 0 held fixed, and
the finite parts of the counterterms set to zero, in accord with theMS
prescription. We have
λ 0 =ZλZφ−^2 λμ ̃ε, (31.11)

with

ln
(
ZλZ−φ^2
)
=
3 λ
16 π^2
1
ε
+O(λ^2 ). (31.12)
LetL 1 (λ) be the coefficient of 1/εin eq. (31.12). Our analysis in section
28 shows that the beta function is then given byβ(λ) =λ^2 L′ 1 (λ). Thus we
find

β(λ) =
3 λ^2
16 π^2
+O(λ^3 ). (31.13)
31: Broken Symmetry and Loop Corrections 202

k k
l
Figure 31.3: TheO(λ) correction to the vacuum expectation value of the
ρfield.

The beta function is positive, which means that the theory becomes more
and more strongly coupled at higher and higher energies.
Now we consider the more interesting case ofm^2 <0, which results in
the spontaneous breakdown of the Z 2 symmetry.
Following the procedure of section 30, we setφ(x) =ρ(x) +v, where
v= (6|m^2 |/λ)^1 /^2 minimizes the potential (withoutZfactors). Then the
lagrangian becomes (withZfactors)

L=−^12 Zφ∂μρ∂μρ−^12 (^34 Zλ−^14 Zm)m^2 ρρ^2
+^12 (Zm−Zλ)(3/λμ ̃ε)^1 /^2 m^3 ρρ
−^16 Zλ(3λμ ̃ε)^1 /^2 mρρ^3 − 241 Zλλμ ̃ερ^4 , (31.14)
wherem^2 ρ= 2|m^2 |. Now we can compute various one-loop corrections.
We begin with the vacuum expectation value ofρ. TheO(λ) correction
is given by the diagrams of fig. (31.3). The three-point vertex factor is
−iZλg 3 , whereg 3 can be read off of eq. (31.14):

g 3 = (3λμ ̃ε)^1 /^2 mρ. (31.15)
The one-point vertex factor isiY, whereYcan also be read off of eq. (31.14):

Y =^12 (Zm−Zλ)(3/λμ ̃ε)^1 /^2 m^3 ρ. (31.16)
Following the discussion of section 9, we then find that

〈 0 |ρ(x)| 0 〉=
(
iY+^12 (−iZλg 3 )^1 i∆(0) ̃
)∫
d^4 y^1 i∆(x−y), (31.17)
plus higher-order corrections. Using eqs. (31.15) and (31.16), and eq. (31.4)
withm^2 →m^2 ρ, the factor in large parentheses in eq. (31.17) becomes

i
2
(3/λ)^1 /^2 m^3 ρ
(
Zm−Zλ+
λ
16 π^2
[
2
ε
+ 1 + ln(μ^2 /m^2 ρ)
]
+O(λ^2 )
)
. (31.18)

UsingZm= 1 +BandZλ= 1 +C, withBandCfrom eqs. (31.7) and
(31.10), the factor in large parentheses in eq. (31.18) becomes

λ
16 π^2
[
κB−κC+ 1 + ln(μ^2 /m^2 ρ)
]
. (31.19)

31: Broken Symmetry and Loop Corrections 203

All the 1/ε’s have canceled. The remaining finite vacuum expectation value
forρ(x) can now be removed by choosing

κB−κC=− 1 −ln(μ^2 /m^2 ρ). (31.20)
This will also cancel all diagrams with one-loop tadpoles.
Next we consider theρpropagator. The diagrams contributing to the
O(λ) correction are shown in fig. (31.4). The counterterm insertion is−iX,
where, again reading off of eq. (31.14),

X=Ak^2 + (^34 C−^14 B)m^2 ρ. (31.21)
Putting together the results of eq. (31.2) for the first diagram (withm^2 →
m^2 ρ), eq. (31.9) for the second (ditto), and eq. (31.21) for the third, we get

Π(k^2 ) =−^12 (λμ ̃ε)^1 i∆(0) + ̃^12 g^23 F(k^2 )−X+O(λ^2 )
=
λ
32 π^2
m^2 ρ
[
2
ε
+ 1 + ln(μ^2 /m^2 ρ)
]
+
λ
32 π^2
m^2 ρ
[
2
ε
+
∫ 1
0
dxln(μ^2 /D)
]
−Ak^2 −(^34 C−^14 B)m^2 ρ+O(λ^2 ). (31.22)
Again using eqs. (31.7) and (31.10) forBandC, we see that all the 1/ε’s
cancel, and we’re left with

Π(k^2 ) =
λ
32 π^2
m^2 ρ
[
1 + ln(μ^2 /m^2 ρ) +
∫ 1
0
dxln(μ^2 /D) +^12 (9κC−κB)
]
+O(λ^2 ). (31.23)
We can now choose to work in an OS scheme, where we require Π(−m^2 ρ) = 0
and Π′(−m^2 ρ) = 0. We see that, to this order inλ, Π(k^2 ) is independent of
k^2. Thus, we automatically have Π′(−m^2 ρ) = 0, and we can choose 9κC−κB
to fix Π(−m^2 ρ) = 0. Together with eq. (31.20), this completely determines
κBandκCto this order inλ.
Next we consider the one-loop correction to the three-pointvertex, given
by the diagrams of fig. (31.5). We wish to show that the infinities are
canceled by the value ofZλ= 1+Cthat we have already determined. The
first diagram in fig. (31.5) is finite, and so for our purposes wecan ignore
it. The remaining three, plus the original vertex, sum up to give

iV 3 (k 1 ,k 2 ,k 3 )div=−iZλg 3 +^12 (−iλ)(−ig 3 )
(
1
i
) 2
×
[
iF(k^21 ) +iF(k 22 ) +iF(k 32 )
]
+O(λ^5 /^2 ), (31.24)
31: Broken Symmetry and Loop Corrections 204

k k
l
l + k
k k k k
l
Figure 31.4:O(λ) corrections to theρpropagator.
k 3
k 2 k 1
k 2
k 3 k 2 k 1 k 3
k 1 k 1
k 3 k 2
Figure 31.5:O(λ) corrections to the vertex for threeρfields.
where the subscript div means that we are keeping only the divergent part.
Using eq. (31.9), we have

V 3 (k 1 ,k 2 ,k 3 )div=−g 3
(
1 +C−
3 λ
16 π^2
1
ε
+O(λ^2 )
)
. (31.25)

From eq. (31.10), we see that the divergent terms do indeed cancel to this
order inλ.
Finally, we have the correction to the four-point vertex. Inthis case,
the divergent diagrams are just those of fig. (31.1), and so the calculation
of the divergent part ofV 4 is exactly the same as it is whenm^2 >0 (but
withmρ in place ofm). Since we have already done that calculation (it
was how we determinedCin the first place), we need not repeat it.
We have thus seen how we can compute the divergent parts of thecoun-
terterms in the simpler case ofm^2 >0, where the Z 2 symmetry is unbroken,
and that these counterterms will also serve to cancel the divergences in the
more complicated case ofm^2 <0, where the Z 2 symmetry is spontaneously
broken. This a general rule for renormalizable theories with spontaneous
symmetry breaking, regardless of the nature of the symmetrygroup.

Reference Notes
Another example of renormalization of a spontaneously broken theory is
worked out inPeskin & Schroeder.

32: Spontaneous Breaking of Continuous Symmetries 205

32 Spontaneous Breaking of Continuous Symmetries (22, 30)2
Symmetries
Prerequisite: 22, 30
Consider the theory (introduced in section 22) of a complex scalar fieldφ
with
L=−∂μφ†∂μφ−m^2 φ†φ−^14 λ(φ†φ)^2. (32.1)

This lagrangian is obviously invariant under the U(1) transformation

φ(x)→e−iαφ(x), (32.2)
whereαis a real number.
Now suppose thatm^2 is negative. The minimum of the potential of
eq. (32.1) is achieved for

φ(x) =√^12 ve−iθ, (32.3)
where
v= (4|m^2 |/λ)^1 /^2 , (32.4)

and the phaseθ is arbitrary; the factor of root-two in eq. (32.3) is con-
ventional. Thus we have a continuous family of minima of the potential,
parameterized byθ. Under the U(1) transformation of eq. (32.2),θchanges
toθ+α; thus the different minimum-energy field configurations are all
related to each other by the symmetry.
In the quantum theory, we therefore expect to find a continuous family
of ground states, labeled byθ, with the property that

〈θ|φ(x)|θ〉=√^12 ve−iθ. (32.5)
Also, according to the discussion in section 30, we expect〈θ′|θ〉= 0 for
θ′ 6 =θ.
Returning to classical language, there is aflat directionin field space
that we can move along without changing the energy. The physical con-
sequence of this is the existence of a massless particle called aGoldstone
boson.
Let us see how this works in more detail. We first choose the phase
θ= 0, and then write

φ(x) =√^12 [v+a(x) +ib(x)], (32.6)
whereaandbare real scalar fields. Substituting eq. (32.6) into eq. (32.1),
we find

L=−^12 ∂μa∂μa−^12 ∂μb∂μb
−|m^2 |a^2 −^12 λ^1 /^2 |m|a(a^2 +b^2 )− 161 λ(a^2 +b^2 )^2. (32.7)
32: Spontaneous Breaking of Continuous Symmetries 206

We see from this that theafield has a mass given by^12 m^2 a=|m^2 |. Theb
field, on the other hand, is massless, and we identify it as theGoldstone
boson.
A different parameterization brings out the role of the massless field
more clearly. We write

φ(x) =√^12 (v+ρ(x))e−iχ(x)/v, (32.8)
whereρandχare real scalar fields. Substituting eq. (32.8) into eq. (32.1),
we get

L=−^12 ∂μρ∂μρ−^12
(
1 +
ρ
v
) 2
∂μχ∂μχ
−|m^2 |ρ^2 −^12 λ^1 /^2 |m|ρ^3 − 161 λρ^4. (32.9)
We see from this that theρfield has a mass given by^12 m^2 ρ=|m^2 |, and that
theχfield is massless. These are the same particle masses we foundusing
the parameterization of eq. (32.6). This is not an accident: the particle
masses and scattering amplitudes are independent of field redefinitions.
Note that theχfield does not appear in the potential at all. Thus it
parameterizes the flat direction. In terms of theρandχfields, the U(1)
transformation takes the simple formχ(x)→χ(x) +α.
Does the masslessness of theχfield survive loop corrections? It does.
To see this, we note that if theχfield remains massless, its exact propagator
∆ ̃χ(k^2 ) should have a pole atk^2 = 0; equivalently, the self-energy Πχ(k^2 ),
related to the propagator by∆ ̃χ(k^2 ) = 1/[k^2 −Πχ(k^2 )], should satisfy
Π(0) = 0.
We can evaluate Πχ(0) by summing all 1PI diagrams with two external
χlines, each with four-momentumk= 0. We note from eq. (32.9) that the
derivatives acting on theχfields imply that the vertex factors for theρχχ
andρρχχvertices are each proportional tok 1 ·k 2 , wherek 1 andk 2 are the
momenta of the twoχlines that meet at that vertex. Since the external
lines have zero momentum, the attached vertices vanish; hence, Πχ(0) = 0,
and theχparticle remains massless.
The same conclusion can be reached by considering the quantum action
Γ(φ), which includes all loop corrections. According to our discussion in
section 29, the quantum action has the same symmetries as theclassical
action. Therefore, in the case at hand,

Γ(φ) = Γ(e−iαφ). (32.10)
Spontaneous symmetry breaking occurs if the minimum of Γ(φ) is at a
constant, nonzero value ofφ. Because of eq. (32.10), the phase of this

32: Spontaneous Breaking of Continuous Symmetries 207

constant is arbitrary. Therefore, there must be a flat direction in field
space, corresponding to the phase ofφ(x). The physical consequence of
this flat direction is a massless particle, the Goldstone boson.
All of this has a straightforward extension to the nonabelian case. Con-
sider
L=−^12 ∂μφi∂μφi−^12 m^2 φiφi− 161 λ(φiφi)^2 , (32.11)

where a repeated index is summed. This lagrangian is invariant under the
infinitesimal SO(N) transformation

δφi=−iθa(Ta)ijφj, (32.12)
where runs from 1 to^12 N(N−1),θais a set of^12 N(N−1) real, infinitesi-
mal parameters, and each antisymmetric generator matrixTahas a single
nonzero entry−iabove the main diagonal, and a corresponding +ibelow
the main diagonal.
Now let us takem^2 <0 in eq. (32.11). The minimum of the potential
is achieved forφi(x) =vi, wherev^2 =vivi= 4|m^2 |/λ, and the direction
in which theN-component vector~vpoints is arbitrary. In the quantum
theory, we interpretvias the vacuum expectation value (VEV for short)
of the quantum fieldφi(x). We can choose our coordinate system so that
vi=vδiN; that is, the VEV lies entirely in the last component.
Now consider making an infinitesimal SO(N) transformation. This
changes the VEV; we have

vi→vi−iθa(Ta)ijvj
=vδiN−iθa(Ta)iNv. (32.13)
For some choices ofθa, the second term on the right-hand side of eq. (32.13)
vanishes. This happens if the correspondingTahas no nonzero entry in the
last column. There areN− 1 Ta’s with a nonzero entry in the last column:
those with the−iin the first row and last column, in the second row and
last column, etc, down to theN− 1 throw and last column. TheseTa’s are
said to bebrokengenerators. A generator is broken if (Ta)ijvj 6 = 0, and
unbroken if (Ta)ijvj= 0.
An infinitesimal SO(N) transformation that involves a broken genera-
tor changes the VEV of the field, but not the energy. Thus, eachbroken
generator corresponds to aflat directionin field space. Each flat direction
implies the existence of a corresponding massless particle. This isGold-
stone’s theorem: there is one massless Goldstone boson for each broken
generator.
The unbroken generators, on the other hand, do not change theVEV
of the field. Therefore, after rewriting the lagrangian in terms of shifted

32: Spontaneous Breaking of Continuous Symmetries 208

fields (each with zero VEV), there should still be a manifest symmetry cor-
responding to the set of unbroken generators. In the presentcase, the num-
ber of unbroken generators is^12 N(N−1)−(N−1) =^12 (N−1)(N−2). This
is the number of generators of SO(N−1). Therefore, we expect SO(N−1)
to be an obvious symmetry of the lagrangian after it is written in terms of
shifted fields.
Let us see how this works in the present case. We can rewrite eq. (32.11)
as
L=−^12 ∂μφi∂μφi−V(φ), (32.14)

with
V(φ) = 161 λ(φiφi−v^2 )^2 , (32.15)

wherev = (4|m^2 |/λ)^1 /^2 , and the repeated indexiis implicitly summed
from 1 toN. Now letφN(x) =v+ρ(x), and plug this into eq. (32.14).
With the repeated indexinow implicitly summed from 1 toN−1, we have

L=−^12 ∂μφi∂μφi−^12 ∂μρ∂μρ−V(ρ,φ), (32.16)
where

V(ρ,φ) = 161 λ[(v+ρ)^2 +φiφi−v^2 ]^2
= 161 λ(2vρ+ρ^2 +φiφi)^2
=^14 λv^2 ρ^2 +^14 λvρ(ρ^2 +φiφi) + 161 λ(ρ^2 +φiφi)^2. (32.17)
There is indeed a manifest SO(N−1) symmetry in eqs. (32.16) and (32.17).
Also, theN− 1 φifields are massless: they are the expectedN−1 Goldstone
bosons.

Reference Notes
Further discussion of Goldstone’s theorem can be found inGeorgi,Peskin
& Schroeder, andWeinberg II.

Problems
32.1) Consider the Noether currentjμfor the U(1) symmetry of eq. (32.1),
and the corresponding chargeQ.
a) Show thate−iαQφe+iαQ=e+iαφ.
b) Use eq. (32.5) to show thate−iαQ|θ〉=|θ+α〉.
c) Show thatQ| 0 〉 6= 0; that is, the charge does not annihilate the
θ= 0 vacuum. Contrast this with the case of an unbroken symmetry.

32: Spontaneous Breaking of Continuous Symmetries 209

32.2) In problem 24.3, we showed that [φi,Qa] = (Ta)ijφj, whereQais the
Noether charge in the SO(N) symmetric theory. Use this result to
show thatQa| 0 〉6= 0 if and only ifQais broken.

32.3) We define thedecay constantfof the Goldstone boson via

〈k|jμ(x)| 0 〉=ifkμe−ikx, (32.18)
where|k〉is the state of a single Goldstone boson with four-momentum
k, normalized in the usual way,| 0 〉is theθ= 0 vacuum, andjμ(x) is
the Noether current.
a) Computef at tree level. (That is, expressjμin terms of theρ
andχfields, and then use free field theory to compute the matrix
element.) A nonvanishing value offindicates that the corresponding
current is spontaneously broken.
b) Discuss how your result would be modified by higher-order correc-
tions.
Part II
Spin One Half

33: Representations of the Lorentz Group 211

33 Representations of the Lorentz Group (2)
Prerequisite: 2
In section 2, we saw that we could define a unitary operatorU(Λ) that
implemented a Lorentz transformation on a scalar fieldφ(x) via

U(Λ)−^1 φ(x)U(Λ) =φ(Λ−^1 x). (33.1)
As shown in section 2, this implies that the derivative of thefield transforms
as
U(Λ)−^1 ∂μφ(x)U(Λ) = Λμρ∂ ̄ρφ(Λ−^1 x), (33.2)

where the bar on he derivative means that it is with respect tothe argument
x ̄= Λ−^1 x.
Eq. (33.2) suggests that we could define avector fieldAμ(x) that would
transform as
U(Λ)−^1 Aρ(x)U(Λ) = ΛμρAρ(Λ−^1 x), (33.3)

or atensor fieldBμν(x) that would transform as

U(Λ)−^1 Bμν(x)U(Λ) = ΛμρΛνσBρσ(Λ−^1 x). (33.4)
Note that ifBμνis either symmetric,Bμν(x) =Bνμ(x), or antisymmetric,
Bμν(x) =−Bνμ(x), then the symmetry is preserved by the Lorentz trans-
formation. Also, if we take the trace to getT(x)≡gμνBμν(x), then, using
gμνΛμρΛνσ=gρσ, we find thatT(x) transforms like a scalar field,

U(Λ)−^1 T(x)U(Λ) =T(Λ−^1 x). (33.5)
Thus, given a tensor fieldBμν(x) with no particular symmetry, we can
write
Bμν(x) =Aμν(x) +Sμν(x) +^14 gμνT(x), (33.6)

whereAμνis antisymmetric (Aμν=−Aνμ) andSμνis symmetric (Sμν=
Sνμ) and traceless (gμνSμν= 0). The key point is that the fieldsAμν,Sμν,
andT do not mix with each other under Lorentz transformations.
Is it possible to further break apart these fields into still smaller sets
that do not mix under Lorentz transformations? How do we makethis
decomposition intoirreducible representationsof the Lorentz group for a
field carryingnvector indices? Are there any other kinds of indices we
could consistently assign to a field? If so, how do these behave under a
Lorentz transformation?
The answers to these questions are to be found in the theory ofgroup
representations. Let us see how this works for the Lorentz group (in four
spacetime dimensions).

33: Representations of the Lorentz Group 212

Consider a field (not necessarily hermitian) that carries a generic Lorentz
index,φA(x). Under a Lorentz transformation, we have

U(Λ)−^1 φA(x)U(Λ) =LAB(Λ)φB(Λ−^1 x), (33.7)
whereLAB(Λ) is a matrix that depends on Λ. These finite-dimensional
matrices must obey the group composition rule

LAB(Λ′)LBC(Λ) =LAC(Λ′Λ). (33.8)
We say that the matricesLAB(Λ) form arepresentation of the Lorentz
group.
For an infinitesimal transformation Λμν=δμν+δωμν, we can write

U(1+δω) =I+ 2 iδωμνMμν, (33.9)
where the operatorsMμν are thegenerators of the Lorentz group. As
shown in section 2, the generators obey the commutation relations

[Mμν,Mρσ] =i
(
gμρMνσ−(μ↔ν)
)
−(ρ↔σ), (33.10)
which specify theLie algebraof the Lorentz group.
We can identify the components of the angular momentum operatorJ~as
Ji≡^12 εijkMjkand the components of the boost operatorK~ asKi≡Mi^0.
We then find from eq. (33.10) that

[Ji,Jj] = +iεijkJk, (33.11)
[Ji,Kj] = +iεijkKk, (33.12)
[Ki,Kj] =−iεijkJk. (33.13)
For an infinitesimal transformation, we also have

LAB(1+δω) =δAB+ 2 iδωμν(Sμν)AB, (33.14)
Eq. (33.7) then becomes

[φA(x),Mμν] =LμνφA(x) + (Sμν)ABφB(x), (33.15)
whereLμν≡^1 i(xμ∂ν−xν∂μ). Both the differential operatorsLμνand the
representation matrices (Sμν)ABmust separately obey the same commuta-
tion relations as the generators themselves; see problems 2.8 and 2.9.
Our problem now is to find all possible sets of finite-dimensional matri-
ces that obey eq. (33.10), or equivalently eqs. (33.11–33.13). Although the
operatorsMμνmust be hermitian, the matrices (Sμν)ABneed not be.

33: Representations of the Lorentz Group 213

If we restrict our attention to eq. (33.11) alone, we know (from stan-
dard results in the quantum mechanics of angular momentum) that we
can find three (2j+1)×(2j+1) hermitian matricesJ 1 ,J 2 , andJ 3 that
obey eq. (33.11), and that the eigenvalues of (say)J 3 are−j,−j+1,...,+j,
wherejhas the possible values 0,^12 , 1 ,.... We further know that these ma-
trices constitute all of the inequivalent, irreducible representations of the
Lie algebra of SO(3), the rotation group in three dimensions.Inequivalent
means not related by a unitary transformation;irreduciblemeans cannot be
made block-diagonal by a unitary transformation. (The standard deriva-
tion assumes that the matrices are hermitian, but allowing nonhermitian
matrices does not enlarge the set of solutions.) Also, whenjis a half inte-
ger, a rotation by 2πresults in an overall minus sign; these representations
of theLie algebraof SO(3) are therefore actually not represenations of the
groupSO(3), since a 2πrotation should be equivalent to no rotation. As
we saw in section 24, the Lie algebra of SO(3) is the same as theLie algebra
of SU(2); the half-integer representations of this Lie algebradoqualify as
representations of the group SU(2).
We would like to extend these conclusions to encompass the full set of
eqs. (33.11–33.13). In order to do so, it is helpful to define some nonher-
mitian operators whose physical significance is obscure, but which simplify
the commutation relations. These are

Ni≡^12 (Ji−iKi), (33.16)
Ni†≡^12 (Ji+iKi). (33.17)
In terms ofNiandNi†, eqs. (33.11–33.13) become

[Ni,Nj] =iεijkNk, (33.18)
[Ni†,Nj†] =iεijkNk†, (33.19)
[Ni,Nj†] = 0. (33.20)
We see that we have two different SU(2) Lie algebras that are exchanged
by hermitian conjugation. As we just discussed, a representation of the
SU(2) Lie algebra is specified by an integer or half integer; we therefore
conclude that a representation of the Lie algebra of the Lorentz group in
four spacetime dimensions is specified bytwo integers or half-integers n
andn′.
We will label these representations as (2n+1, 2 n′+1); the number of
components of a representation is then (2n+1)(2n′+1). Different compo-
nents within a representation can also be labeled by their angular mo-
mentum representations. To do this, we first note that, from eqs. (33.16)
and (33.17), we haveJi=Ni+Ni†. Thus, deducing the allowed values

33: Representations of the Lorentz Group 214

ofj givennandn′ becomes a standard problem in the addition of an-
gular momenta. The general result is that the allowed valuesofj are
|n−n′|,|n−n′|+1,...,n+n′, and each of these values appears exactly once.
The four simplest and most often encountered representations are (1,1),
(2,1), (1,2), and (2,2). These are given special names:

(1,1) =Scalarorsinglet
(2,1) =Left-handed spinor
(1,2) =Right-handed spinor
(2,2) =Vector (33.21)
It may seem a little surprising that (2,2) is to be identified as the vector
representation. To see that this must be the case, we first note that the
vector representation is irreducible: all the components of a four-vector
mix with each other under a general Lorentz transformation.Secondly, the
vector representation has four components. The only candidate irreducible
representations are (4,1), (1,4), and (2,2). The first two of these contain
angular momentaj =^32 only, whereas (2,2) containsj = 0 andj = 1.
This is just right for a four-vector, whose time component isa scalar under
spatial rotations, and whose space components are a three-vector.
In order to gain a better understanding of what it means for (2,2) to
be the vector representation, we must first investigate the spinor represen-
tations (1,2) and (2,1), which contain angular momentaj=^12 only.

Reference Notes
An extended treatment of representations of the Lorentz group in four
dimensions can be found inWeinberg I.

Problems
33.1) ExpressAμν(x),Sμν(x), andT(x) in terms ofBμν(x).

33.2) Verify that eqs. (33.18–33.20) follow from eqs. (33.11–33.13).

34: Left- and Right-Handed Spinor Fields 215

34 Left- and Right-Handed Spinor Fields (3, 33)
Prerequisite: 3, 33
Consider aleft-handed spinor fieldψa(x), also known as aleft-handed Weyl
field, which is in the (2,1) representation of the Lie algebra of the Lorentz
group. Here the indexais aleft-handed spinor index that takes on two
possible values. Under a Lorentz transformation, we have

U(Λ)−^1 ψa(x)U(Λ) =Lab(Λ)ψb(Λ−^1 x), (34.1)
whereLab(Λ) is a matrix in the (2,1) representation. These matrices satisfy
the group composition rule

Lab(Λ′)Lbc(Λ) =Lac(Λ′Λ). (34.2)
For an infinitesimal transformation Λμν=δμν+δωμν, we can write

Lab(1+δω) =δab+ 2 iδωμν(SμνL )ab, (34.3)
where (SLμν)ab=−(SLνμ)abis a set of 2×2 matrices that obey the same
commutation relations as the generatorsMμν, namely

[SLμν,SρσL] =i
(
gμρSνσL −(μ↔ν)
)
−(ρ↔σ). (34.4)
Using
U(1+δω) =I+ 2 iδωμνMμν, (34.5)

eq. (34.1) becomes

[ψa(x),Mμν] =Lμνψa(x) + (SμνL )abψb(x), (34.6)
whereLμν =^1 i(xμ∂ν−xν∂μ). TheLμν term in eq. (34.6) would also be
present for a scalar field, and is not the focus of our current interest; we
will suppress it by evaluating the fields at the spacetime origin,xμ= 0.
Recalling thatMij=εijkJk, whereJkis the angular momentum operator,
we have
εijk[ψa(0),Jk] = (SLij)abψb(0). (34.7)
Recall that the (2,1) representation of the Lorentz group includes an-
gular momentumj=^12 only. For a spin-one-half operator, the standard
convention is that the matrix on the right-hand side of eq. (34.7) is^12 εijkσk,
where we have suppressed the row indexaand the column indexb, and
whereσkis a Pauli matrix:

σ 1 =
(
0 1
1 0
)
, σ 2 =
(
0 −i
i 0
)
, σ 3 =
(
1 0
0 − 1
)
. (34.8)

34: Left- and Right-Handed Spinor Fields 216

We therefore conclude that

(SLij)ab=^12 εijkσk, (34.9)
Thus, for example, settingi=1 andj=2 yields (SL^12 )ab=^12 ε^12 kσk=^12 σ 3 ,
and so (SL^12 ) 11 = +^12 , (SL^12 ) 22 =−^12 , and (S^12 L) 12 = (S^12 L) 21 = 0.
Once we have the (2,1) representation matrices for the angular momen-
tum operatorJi, we can easily get them for the boost operatorKk=Mk^0.
This is becauseJk =Nk+Nk†andKk =i(Nk−Nk†), and, acting on a
field in the (2,1) representation,Nk†is zero. Therefore, the representation
matrices forKkare simplyitimes those forJk, and so

(SkL^0 )ab=^12 iσk. (34.10)
Now consider taking the hermitian conjugate of the left-handed spinor
fieldψa(x). Recall that hermitian conjugation swaps the two SU(2) Lie
algebras that comprise the Lie algebra of the Lorentz group. Therefore,
the hermitian conjugate of a field in the (2,1) representation should be a
field in the (1,2) representation; such a field is called aright-handed spinor
fieldor aright-handed Weyl field. We will distinguish the indices of the
(1,2) representation from those of the (2,1) representation by putting dots
over them. Thus, we write

[ψa(x)]†=ψ†a ̇(x). (34.11)
Under a Lorentz transformation, we have

U(Λ)−^1 ψ†a ̇(x)U(Λ) =Ra ̇
b ̇
(Λ)ψb† ̇(Λ−^1 x), (34.12)
whereRa ̇ ̇b(Λ) is a matrix in the (1,2) representation. These matrices satisfy
the group composition rule

Ra ̇ ̇b(Λ′)Rb ̇c ̇(Λ) =Ra ̇c ̇(Λ′Λ). (34.13)
For an infinitesimal transformation Λμν=δμν+δωμν, we can write

Ra ̇b ̇(1+δω) =δa ̇ ̇b+ 2 iδωμν(SRμν)a ̇b ̇, (34.14)
where (SRμν)a ̇b ̇ =−(SRνμ)a ̇b ̇ is a set of 2×2 matrices that obey the same
commutation relations as the generatorsMμν. We then have

[ψ†a ̇(0),Mμν] = (SRμν)a ̇
̇b
ψ† ̇b(0). (34.15)
Taking the hermitian conjugate of this equation, we get

[Mμν,ψa(0)] = [(SRμν)a ̇
b ̇
]∗ψb(0). (34.16)
34: Left- and Right-Handed Spinor Fields 217

Comparing this with eq. (34.6), we see that

(SRμν)a ̇
b ̇
=−[(SLμν)ab]∗. (34.17)
In the previous section, we examined the Lorentz-transformation prop-
erties of a field carrying two vector indices. To help us get better acquainted
with the properties of spinor indices, let us now do the same for a field that
carries two (2,1) indices. Call this fieldCab(x). Under a Lorentz transfor-
mation, we have

U(Λ)−^1 Cab(x)U(Λ) =Lac(Λ)Lbd(Λ)Ccd(Λ−^1 x). (34.18)
The question we wish to address is whether or not the four components of
Cabcan be grouped into smaller sets that do not mix with each other under
Lorentz transformations.
To answer this question, recall from quantum mechanics thattwo spin-
one-half particles can be in a state of total spin zero, or total spin one.
Furthermore, the single spin-zero state is the uniqueantisymmetriccom-
bination of the two spin-one-half states, and the three spin-one states are
the threesymmetriccombinations of the two spin-one-half states. We can

write this schematically as 2⊗2 = 1A⊕ (^3) S, where we label the representa-
tion of SU(2) by the number of its components, and the subscripts S and
A indicate whether that representation appears in the symmetric or anti-
symmetric combination of the two 2’s. For the Lorentz group,the relevant
relation is (2,1)⊗(2,1) = (1,1)A⊕(3,1)S. This implies that we should be
able to write
Cab(x) =εabD(x) +Gab(x), (34.19)
whereD(x) is a scalar field,εab=−εbais an antisymmetric set of constants,
andGab(x) =Gba(x). The symbolεabis uniquely determined by its sym-
metry properties up to an overall constant; we will chooseε 21 =−ε 12 = +1.
SinceD(x) is a Lorentz scalar, eq. (34.19) is consistent with eq. (34.18)
only if
Lac(Λ)Lbd(Λ)εcd=εab. (34.20)
This means thatεabis aninvariant symbolof the Lorentz group: it does
not change under a Lorentz transformation that acts on all ofits indices.
In this way,εabis analogous to the metricgμν, which is also an invariant
symbol, since
ΛμρΛνσgρσ=gμν. (34.21)
We usegμν and its inversegμνto raise and lower vector indices, and
we can useεaband and its inverseεabto raise and lower left-handed spinor
indices. Here we defineεabvia
ε^12 =ε 21 = +1, ε^21 =ε 12 =− 1. (34.22)

34: Left- and Right-Handed Spinor Fields 218

With this definition, we have

εabεbc=δac, εabεbc=δac. (34.23)
We can then define
ψa(x)≡εabψb(x). (34.24)

We also have (suppressing the spacetime argument of the field)

ψa=εabψb=εabεbcψc=δacψc, (34.25)
as we would expect. However, the antisymmetry ofεab means that we
must be careful with minus signs; for example, eq. (34.24) can be written
in various ways, such as

ψa=εabψb=−εbaψb=−ψbεba=ψbεab. (34.26)
We must also be careful about signs when we contract indices,since

ψaχa=εabψbχa=−εbaψbχa=−ψbχb. (34.27)
In section 35, we will (mercifully) develop an index-free notation that au-
tomatically keeps track of these essential (but annoying) minus signs.
An exactly analogous discussion applies to the second SU(2)factor;
from the group-theoretic relation (1,2)⊗(1,2) = (1,1)A⊕(1,3)S, we can
deduce the existence of an invariant symbolεa ̇ ̇b=−ε ̇ba ̇. We will normalize
εa ̇ ̇baccording to eq. (34.22). Then eqs. (34.23–34.27) hold ifallthe undotted
indices are replaced by dotted indices.
Now consider a field carrying one undotted and one dotted index,Aaa ̇(x).
Such a field is in the (2,2) representation, and in section 33 we concluded
that the (2,2) representation was the vector representation. We would more
naturally write a field in the vector representation asAμ(x). There must,
then, be a dictionary that gives us the components ofAaa ̇(x) in terms of
the components ofAμ(x); we can write this as

Aaa ̇(x) =σμaa ̇Aμ(x), (34.28)
whereσμaa ̇ is another invariant symbol. That such a symbol must exist can
be deduced from the group-theoretic relation

(2,1)⊗(1,2)⊗(2,2) = (1,1)⊕.... (34.29)
As we will see in section 35, it turns out to be consistent withour already
established conventions forSLμνandSμνR to choose

σaμa ̇= (I,~σ). (34.30)
34: Left- and Right-Handed Spinor Fields 219

Thus, for example,σ 131 ̇= +1,σ^322 ̇=−1,σ^312 ̇=σ^321 ̇= 0.
In general, whenever the product of a set of representationsincludes
the singlet, there is a corresponding invariant symbol. Forexample, we can
deduce the existence ofgμν=gνμfrom

(2,2)⊗(2,2) = (1,1)S⊕(1,3)A⊕(3,1)A⊕(3,3)S. (34.31)
Another invariant symbol, theLevi-Civita symbol, follows from

(2,2)⊗(2,2)⊗(2,2)⊗(2,2) = (1,1)A⊕... , (34.32)
where the subscript A denotes the completely antisymmetricpart. The
Levi-Civita symbol isεμνρσ, which is antisymmetric on exchange of any
pair of its indices, and is normalized viaε^0123 = +1. To see thatεμνρσis
invariant, we note that ΛμαΛνβΛργΛσδεαβγδis antisymmetric on exchange
of any two of its uncontracted indices, and therefore must beproportional
toεμνρσ. The constant of proportionality works out to be det Λ, whichis
+1 for a proper Lorentz transformation.
We are finally ready to answer a question we posed at the beginning of
section 33. There we considered a fieldBμν(x) carrying two vector indices,
and we decomposed it as

Bμν(x) =Aμν(x) +Sμν(x) +^14 gμνT(x), (34.33)
whereAμνis antisymmetric (Aμν=−Aνμ) andSμνis symmetric (Sμν=
Sνμ) and traceless (gμνSμν= 0). We asked whether further decomposition
into still smaller irreducible representations was possible. The answer to
this question can be found in eq. (34.31). Obviously,T(x) corresponds to
(1,1), andSμν(x) to (3,3).^1 But, according to eq. (34.31), the antisymmet-
ric fieldAμν(x) should correspond to (3,1)⊕(1,3). A field in the (3,1)
representation carries a symmetric pair of left-handed (undotted) spinor
indices; its hermitian conjugate is a field in the (1,3) representation that
carries a symmetric pair of right-handed (dotted) spinor indices. We should,
then, be able to find a mapping, analogous to eq. (34.28), thatgivesAμν(x)
in terms of a fieldGab(x) and its hermitian conjugateG†a ̇b ̇(x).
This mapping is provided by the generator matricesSLμνandSμνR. We
first note that the Pauli matrices are traceless, and so eqs. (34.9) and
(34.10) imply that (SμνL )aa = 0. Using eq. (34.24), we can rewrite this
asεab(SLμν)ab= 0. Sinceεabis antisymmetric, (SμνL )abmust be symmetric
on exchange of its two spinor indices. An identical argumentshows that

(^1) Note that a symmetric traceless tensor has three independent diagonal components,
and six independent off-diagonal components, for a total of nine, the number of compo-
nents of the (3,3) representation.

34: Left- and Right-Handed Spinor Fields 220

(SRμν)a ̇ ̇bmust be symmetric on exchange of its two spinor indices. Further-
more, according to eqs. (34.9) and (34.10), we have

(S^10 L)ab=−i(SL^23 )ab. (34.34)
This can be written covariantly with the Levi-Civita symbolas

(SLμν)ab=−i 2 εμνρσ(SLρσ)ab. (34.35)
Similarly,
(SμνR )a ̇b ̇= + 2 iεμνρσ(SRρσ)a ̇b ̇. (34.36)

Eq. (34.36) follows from taking the complex conjugate of eq.(34.35) and
using eq. (34.17).
Now, given a fieldGab(x) in the (3,1) representation, we can map it
into aself-dual antisymmetric tensorGμν(x) via

Gμν(x)≡(SμνL )abGab(x). (34.37)
Byself-dual, we mean thatGμν(x) obeys

Gμν(x) =− 2 iεμνρσGρσ(x). (34.38)
Taking the hermitian conjugate of eq. (34.37), and using eq.(34.17), we get

G†μν(x) =−(SRμν)a ̇
̇b
G†a ̇ ̇b(x), (34.39)
which isanti-self-dual,

G†μν(x) = + 2 iεμνρσG†ρσ(x). (34.40)
Given a hermitian antisymmetric tensor fieldAμν(x), we can extract its
self-dual and anti-self-dual parts via

Gμν(x) =^12 Aμν(x)−i 4 εμνρσAρσ(x), (34.41)
G†μν(x) =^12 Aμν(x) +i 4 εμνρσAρσ(x). (34.42)
Then we have
Aμν(x) =Gμν(x) +G†μν(x). (34.43)

The fieldGμν(x) is in the (3,1) representation, and the fieldG†μν(x) is in
the (1,3) representation; these do not mix under Lorentz transformations.

Problems
34.1) Verify that eq. (34.6) follows from eq. (34.1).

34: Left- and Right-Handed Spinor Fields 221

34.2) Verify that eqs. (34.9) and (34.10) obey eq. (34.4).

34.3) Show that the Levi-Civita symbol obeys

εμνρσεαβγσ= −δμαδνβδργ−δμβδνγδρα−δμγδναδρβ
+δμβδναδργ+δμαδνγδρβ+δμγδνβδρα, (34.44)
εμνρσεαβρσ=−2(δμαδνβ−δμβδνα), (34.45)
εμνρσεανρσ=− 6 δμα. (34.46)
34.4) Consider a fieldCa...ca... ̇ c ̇(x), withNundotted indices andMdotted
indices, that is furthermore symmetric on exchange of any pair of un-
dotted indices, and also symmetric on exchange of any pair ofdotted
indices. Show that this field corresponds to a single irreducible rep-
resentation (2n+1, 2 n′+1) of the Lorentz group, and identifynand
n′.

35: Manipulating Spinor Indices 222

35 Manipulating Spinor Indices (34)
Prerequisite: 34
In section 34 we introduced the invariant symbolsεab,εab,εa ̇b ̇, andεa ̇b ̇,
where

ε^12 =ε^1 ̇^2 ̇=ε 21 =ε 2 ̇ 1 ̇= +1, ε^21 =ε^2 ̇^1 ̇=ε 12 =ε 1 ̇ 2 ̇=− 1. (35.1)
We use theεsymbols to raise and lower spinor indices, contracting the
second index on theε. (If we contract the first index instead, then there is
an extra minus sign).
Another invariant symbol is

σaμa ̇= (I,~σ), (35.2)
whereIis the 2×2 identity matrix, and

σ 1 =
(
0 1
1 0
)
, σ 2 =
(
0 −i
i 0
)
, σ 3 =
(
1 0
0 − 1
)
(35.3)
are the Pauli matrices.
Now let us consider some combinations of invariant symbols with some
indices contracted, such asgμνσμaa ̇σbνb ̇. This object must also be invariant.
Then, since it carries two undotted and two dotted spinor indices, it must
be proportional toεabεa ̇ ̇b. Using eqs. (35.1) and (35.2), we can laboriously
check this; it turns out to be correct.^1 The proportionality constant works
out to be minus two:
σμaa ̇σμbb ̇=− 2 εabεa ̇b ̇. (35.4)

Similarly,εabεa ̇b ̇σaμa ̇σbν ̇bmust be proportional togμν, and the proportionality
constant is again minus two:

εabεa ̇
̇b
σμaa ̇σνbb ̇=− 2 gμν. (35.5)
Next, let’s see what we can learn about the generator matrices (SLμν)ab
and (SRμν)a ̇ ̇bfrom the fact thatεab,εa ̇b ̇, andσμaa ̇ are all invariant symbols.
Begin with
εab=L(Λ)acL(Λ)bdεcd, (35.6)

which expresses the Lorentz invariance ofεab. For an infinitesimal trans-
formation Λμν=δμν+δωμν, we have

Lab(1+δω) =δab+ 2 iδωμν(SμνL )ab, (35.7)
(^1) If it did not turn out to be correct, then eq. (35.2) would not be a viable choice of
numerical values for this symbol.

35: Manipulating Spinor Indices 223

and eq. (35.6) becomes

εab=εab+i 2 δωμν
[
(SLμν)acεcb+ (SLμν)bdεad
]
+O(δω^2 )
=εab+i 2 δωμν
[
−(SLμν)ab+ (SLμν)ba
]
+O(δω^2 ). (35.8)
Since eq. (35.8) holds for any choice ofδωμν, it must be that the factor in
square brackets vanishes. Thus we conclude that (SLμν)ab= (SLμν)ba, which
we had already deduced in section 34 by a different method. Similarly,
starting from the Lorentz invariance ofεa ̇b ̇, we can show that (SμνR)a ̇b ̇ =
(SRμν)b ̇a ̇.
Next, start from

σaρa ̇= ΛρτL(Λ)abR(Λ)a ̇b ̇σbτb ̇, (35.9)
which expresses the Lorentz invariance ofσρaa ̇. For an infinitesimal trans-
formation, we have

Λρτ=δρτ+i 2 δωμν(SVμν)ρτ, (35.10)
Lab(1+δω) =δab+ 2 iδωμν(SμνL )ab, (35.11)
Ra ̇b ̇(1+δω) =δa ̇ ̇b+ 2 iδωμν(SμνR )a ̇b ̇, (35.12)
where
(SVμν)ρτ≡^1 i(gμρδντ−gνρδμτ). (35.13)

Substituting eqs. (35.10–35.13) into eq. (35.9) and isolating the coefficient
ofδωμνyields

(gμρδντ−gνρδμτ)στaa ̇+i(SLμν)abσρba ̇+i(SRμν)a ̇ ̇bσρab ̇= 0. (35.14)
Now multiply byσρcc ̇to get

σμcc ̇σνaa ̇−σνcc ̇σμaa ̇+i(SLμν)abσρba ̇σρcc ̇+i(SRμν)a ̇
b ̇
σaρ ̇bσρcc ̇= 0. (35.15)
Next use eq. (35.4) in each of the last two terms to get

σcμc ̇σaνa ̇−σcνc ̇σaμa ̇+ 2i(SLμν)acεa ̇c ̇+ 2i(SRμν)a ̇c ̇εac= 0. (35.16)
If we multiply eq. (35.16) byεa ̇c ̇, and remember thatεa ̇c ̇(SRμν)a ̇c ̇= 0 and
thatεa ̇c ̇εa ̇c ̇=−2, we get a formula for (SLμν)ac, namely

(SμνL)ac= 4 iεa ̇c ̇(σμaa ̇σνcc ̇−σνaa ̇σμcc ̇). (35.17)
35: Manipulating Spinor Indices 224

Similarly, if we multiply eq. (35.16) byεac, we get

(SμνR)a ̇c ̇= 4 iεac(σμaa ̇σνcc ̇−σνaa ̇σμcc ̇). (35.18)
These formulae can be made to look a little nicer if we define

̄σμaa ̇ ≡εabεa ̇ ̇bσμb ̇b. (35.19)
Numerically, it turns out that

σ ̄μaa ̇ = (I,−~σ). (35.20)
Using ̄σμ, we can write eqs. (35.17) and (35.18) as

(SLμν)ab= +i 4 (σμ ̄σν−σν ̄σμ)ab, (35.21)
(SRμν)a ̇b ̇ =−i 4 ( ̄σμσν− ̄σνσμ)a ̇b ̇. (35.22)
In eq. (35.22), we have suppressed a contracted pair of undotted indices
arranged ascc, and in eq. (35.21), we have suppressed a contracted pair of
dotted indices arranged asc ̇c ̇.
We will adopt this as a general convention: a missing pair of contracted,
undotted indices is understood to be written ascc, and a missing pair of
contracted, dotted indices is understood to be written asc ̇c ̇. Thus, ifχand
ψare two left-handed Weyl fields, we have

χψ=χaψa and χ†ψ†=χ†a ̇ψ†a ̇. (35.23)
We expect Weyl fields to describe spin-one-half particles, and (by the spin-
statistics theorem) these particles must befermions. Therefore the corre-
spoding fields mustanticommute, rather than commute. That is, we should
have
χa(x)ψb(y) =−ψb(y)χa(x). (35.24)

Thus we can rewrite eq. (35.23) as

χψ=χaψa=−ψaχa=ψaχa=ψχ. (35.25)
The second equality follows from anticommutation of the fields, and the
third from switching aa toaa (which introduces an extra minus sign).
Eq. (35.25) tells us thatχψ=ψχ, which is a nice feature of this notation.
Furthermore, if we take the hermitian conjugate ofχψ, we get

(χψ)†= (χaψa)†= (ψa)†(χa)†=ψa† ̇χ†a ̇=ψ†χ†. (35.26)
That (χψ)†=ψ†χ†is just what we would expect if we ignored the indices
completely. Of course, by analogy with eq. (35.25), we also haveψ†χ†=
χ†ψ†.

35: Manipulating Spinor Indices 225

In order to tell whether a spinor field is left-handed or right-handed
when its spinor index is suppressed, we will adopt the convention that a
right-handed field is always written as the hermitian conjugate of a left-
handed field. Thus, a right-handed field is always written with a dagger,
and a left-handed field is always written without a dagger.
Let’s try computing the hermitian conjugate of something a little more
complicated:
ψ†σ ̄μχ=ψ†a ̇σ ̄μac ̇ χc. (35.27)

This behaves like a vector field under Lorentz transformations,

U(Λ)−^1 [ψ†σ ̄μχ]U(Λ) = Λμν[ψ†σ ̄νχ]. (35.28)
(To avoid clutter, we suppressed the spacetime argument of the fields; as
usual, it isxon the left-hand side and Λ−^1 xon the right.) The hermitian
conjugate of eq. (35.27) is

[ψ†σ ̄μχ]†= [ψ†a ̇σ ̄μac ̇χc]†
=χ†c ̇( ̄σμac ̇)∗ψa
=χ†c ̇ ̄σμca ̇ψa
=χ†σ ̄μψ. (35.29)
In the third line, we used the hermiticity of the matrices ̄σμ= (I,−~σ).
We will get considerably more practice with this notation inthe follow-
ing sections.

Problems
35.1) Verify that eq. (35.20) follows from eqs. (35.2) and (35.19). Hint:
write everything in “matrix multiplication” order, and note that, nu-
merically,εab=−εab=iσ 2. Then make use of the properties of the
Pauli matrices.

35.2) Verify that eq. (35.21) is consistent with eqs. (34.9)and (34.10).

35.3) Verify that eq. (35.22) is consistent with eq. (34.17).

35.4) Verify eq. (35.5).

36: Lagrangians for Spinor Fields 226

36 Lagrangians for Spinor Fields (22, 35)
Prerequisite: 22, 35
Suppose we have a left-handed spinor fieldψa. We would like to find a
suitable lagrangian for it. This lagrangian must be Lorentzinvariant, and
it must be hermitian. We would also like it to be quadratic inψ and
its hermitian conjugateψ†a ̇, because this will lead to a linear equation of
motion, with plane-wave solutions. We want plane-wave solutions because
these describe free particles, the starting point for a theory of interacting
particles.
Let us begin with terms with no derivatives. The only possibility is
ψψ=ψaψa=εabψbψa, plus its hermitian conjugate. Because of anticom-
mutation of the fields (ψbψa=−ψaψb), this expression does not vanish (as
it would if the fields commuted), and so we can use it as a term inL.
Next we need a term with derivatives. The obvious choice is∂μψ∂μψ,
plus its hermitian conjugate. This, however, yields a hamiltonian that is
unbounded below, which is unacceptable. To get a bounded hamiltonian,
the kinetic term must involve bothψandψ†. A candidate isiψ†σ ̄μ∂μψ.
This not hermitian, but

(iψ†σ ̄μ∂μψ)†= (iψa† ̇σ ̄μac ̇ ∂μψc)†
=−i∂μψc† ̇( ̄σμac ̇)∗ψa
=−i∂μψc† ̇ ̄σμca ̇ ψa
=iψc† ̇ ̄σμca ̇ ∂μψa−i∂μ(ψc† ̇ ̄σμca ̇ψa).
=iψ†σ ̄μ∂μψ−i∂μ(ψ† ̄σμψ). (36.1)
In the third line, we used the hermiticity of the matrices ̄σμ= (I,−~σ). In
the fourth line, we used−(∂A)B =A∂B−∂(AB). In the last line, the
second term is a total divergence, and vanishes (with suitable boundary
conditions on the fields at infinity) when we integrate it overd^4 xto get
the actionS. Thusiψ†σ ̄μ∂μψhas the hermiticity properties necessary for
a term inL.
Our complete lagrangian forψis then

L=iψ†σ ̄μ∂μψ−^12 mψψ−^12 m∗ψ†ψ†, (36.2)
wheremis a complex parameter with dimensions of mass. The phase ofm
is actually irrelevant: ifm=|m|eiα, we can setψ=e−iα/^2 ψ ̃in eq. (36.2);
then we get a lagrangian forψ ̃that is identical to eq. (36.2), but withm
replaced by|m|. So we can, without loss of generality, takemto be real

36: Lagrangians for Spinor Fields 227

and positive in the first place, and that is what we will do, settingm∗=m
in eq. (36.2).
The equation of motion forψis then

0 =−
δS
δψ†
=−i ̄σμ∂μψ+mψ†, (36.3)
Restoring the spinor indices, this reads

0 =−iσ ̄μac ̇ ∂μψc+mψ†a ̇. (36.4)
Taking the hermitian conjugate (or, equivalently, computing−δS/δψ), we
get

0 = +i( ̄σμac ̇)∗∂μψ†c ̇+mψa
= +iσ ̄μca ̇ ∂μψ†c ̇+mψa
=−iσaμc ̇∂μψ†c ̇+mψa. (36.5)
In the second line, we used the hermiticity of the matrices ̄σμ= (I,−~σ).
In the third, we lowered the undotted index, and switchedc ̇c ̇toc ̇c ̇, which
gives an extra minus sign.
Eqs. (36.5) and (36.4) can be combined to read
(
mδac −iσaμc ̇∂μ
−i ̄σμac ̇ ∂μ mδa ̇c ̇

)(
ψc
ψ†c ̇
)
= 0. (36.6)
We can write this more compactly by introducing the 4× 4 gamma matrices

γμ≡
(
0 σaμc ̇
̄σμac ̇ 0
)
. (36.7)

Using the sigma-matrix relations,

(σμσ ̄ν+σνσ ̄μ)ac=− 2 gμνδac,
( ̄σμσν+ ̄σνσμ)a ̇c ̇=− 2 gμνδa ̇c ̇, (36.8)
which are most easily derived from the numerical formulaeσaμa ̇= (I,~σ) and
σ ̄μaa ̇ = (I,−~σ), we see that the gamma matrices obey

{γμ,γν}=− 2 gμν, (36.9)
where{A,B} ≡AB+BAdenotes the anticommutator, and there is an
understood 4×4 identity matrix on the right-hand side. We also introduce
a four-componentMajorana field

Ψ≡
(
ψc
ψ†c ̇
)
. (36.10)

36: Lagrangians for Spinor Fields 228

Then eq. (36.6) becomes

(−iγμ∂μ+m)Ψ = 0. (36.11)
This is theDirac equation. We first encountered it in section 1, where the
gamma matrices were given different names (β=γ^0 andαk=γ^0 γk). Also,
in section 1 we were trying (and failing) to interpret Ψ as a wave function,
rather than as a quantum field.
Now consider a theory of two left-handed spinor fields with anSO(2)
symmetry,
L=iψi†σ ̄μ∂μψi−^12 mψiψi−^12 mψi†ψ†i, (36.12)

where the spinor indices are suppressed andi= 1,2 is implicitly summed.
As in the analogous case of two scalar fields discussed in sections 22 and
23, this lagrangian is invariant under the SO(2) transformation

(
ψ 1
ψ 2
)
→
(
cosα sinα
−sinα cosα
)(
ψ 1
ψ 2
)
. (36.13)

We can write the lagrangian so that the SO(2) symmetry appears as a U(1)
symmetry instead; let

χ=√^12 (ψ 1 +iψ 2 ), (36.14)
ξ=√^12 (ψ 1 −iψ 2 ). (36.15)
In terms of these fields, we have

L=iχ†σ ̄μ∂μχ+iξ†σ ̄μ∂μξ−mχξ−mξ†χ†. (36.16)
Eq. (36.16) is invariant under the U(1) version of eq. (36.13),

χ→e−iαχ ,
ξ→e+iαξ. (36.17)
Next, let us derive the equations of motion that we get from eq. (36.16),
following the same procedure that ultimately led to eq. (36.6). The result
is (
mδac −iσμac ̇∂μ
−i ̄σμac ̇ ∂μ mδa ̇c ̇

)(
χc
ξ†c ̇
)
= 0. (36.18)
We can now define a four-componentDirac field

Ψ≡
(
χc
ξ†c ̇
)
, (36.19)
36: Lagrangians for Spinor Fields 229

which obeys theDirac equation, eq. (36.11). (We have annoyingly used the
same symbol Ψ to denote both a Majorana field and a Dirac field; these are
different objects, and so we must always announce which is meant when we
write Ψ.)
We can also write the lagrangian, eq. (36.16), in terms of theDirac field
Ψ, eq. (36.19). First we take the hermitian conjugate of Ψ to get

Ψ†= (χ†a ̇, ξa). (36.20)
Introduce the matrix

β≡
(
0 δa ̇c ̇
δac 0
)
. (36.21)

Numerically,β=γ^0. However, the spinor index structure ofβandγ^0 is
different, and so we will distinguish them. Givenβ, we define

Ψ≡Ψ†β= (ξa, χ†a ̇). (36.22)
Then we have
ΨΨ =ξaχa+χ†a ̇ξ†a ̇. (36.23)

Also,
Ψγμ∂μΨ =ξaσaμc ̇∂μξ†c ̇+χ†a ̇ ̄σμac ̇ ∂μχc. (36.24)

UsingA∂B=−(∂A)B+∂(AB), the first term on the right-hand side of
eq. (36.24) can be rewritten as

ξaσμac ̇∂μξ†c ̇=−(∂μξa)σμac ̇ξ†c ̇+∂μ(ξaσaμc ̇ξ†c ̇). (36.25)
Then the first term on the right-hand side of eq. (36.25) can berewritten
as
−(∂μξa)σμac ̇ξ†c ̇= +ξ†c ̇σμac ̇∂μξa= +ξ†c ̇σ ̄μca ̇ ∂μξa. (36.26)

Here we used anticommutation of the fields to get the first equality, and
switchedc ̇c ̇ toc ̇c ̇andaa toaa (thus generating two minus signs) to get
the second. Combining eqs. (36.24–36.26), we get

Ψγμ∂μΨ =χ† ̄σμ∂μχ+ξ†σ ̄μ∂μξ+∂μ(ξσμξ†). (36.27)
Therefore, up to an irrelevant total divergence, we have

L=iΨγμ∂μΨ−mΨΨ. (36.28)
This form of the lagrangian is invariant under the U(1) transformation

Ψ→e−iαΨ,
Ψ→e+iαΨ, (36.29)
36: Lagrangians for Spinor Fields 230

which, given eq. (36.19), is the same as eq. (36.17). The Noether current
associated with this symmetry is

jμ=ΨγμΨ =χ†σ ̄μχ−ξ†σ ̄μξ. (36.30)
In quantum electrodynamics, the electromagnetic current iseΨγμΨ, where
eis the charge of the electron.
As in the case of a complex scalar field with a U(1) symmetry, there is
an additional discrete symmetry, calledcharge conjugation, that enlarges
SO(2) to O(2). Charge conjugation simply exchangesχandξ. We can
define a unitarycharge conjugation operator Cthat implements this,

C−^1 χa(x)C=ξa(x),
C−^1 ξa(x)C=χa(x), (36.31)
where, for the sake of precision, we have restored the spinorindex and
spacetime argument. We then haveC−^1 L(x)C=L(x).
To express eq. (36.31) in terms of the Dirac field, eq. (36.19), we first
introduce thecharge conjugation matrix

C ≡
(
εac 0
0 εa ̇c ̇
)
. (36.32)

Next we notice that, if we take the transpose ofΨ, eq. (36.22), we get

ΨT=
(
ξa
χ†a ̇
)
. (36.33)

Then, if we multiply byC, we get a field that we will call ΨC, thecharge
conjugateof Ψ,

ΨC≡CΨT=
(
ξa
χ†a ̇
)
. (36.34)

We see that ΨCis the same as the original field Ψ, eq. (36.19), except that
the roles ofχandξhave been switched. We therefore have

C−^1 Ψ(x)C= ΨC(x) (36.35)
for a Dirac field.
The charge conjugation matrix has a number of useful properties. As a
numerical matrix, it obeys

CT=C†=C−^1 =−C, (36.36)
36: Lagrangians for Spinor Fields 231

and we can also write it as

C=
(
−εac 0
0 −εa ̇c ̇
)
. (36.37)

A result that we will need later is

C−^1 γμC=
(
εab 0
0 εa ̇b ̇
)( 0 σμ
bc ̇
̄σμbc ̇ 0
)(
εce 0
0 εc ̇e ̇
)
=
( 0 εabσμ
bc ̇ε
c ̇e ̇
εa ̇ ̇b ̄σμ ̇bcεce 0
)
=
(
0 −σ ̄μae ̇
−σμae ̇ 0
)
. (36.38)

The minus signs in the last line come from raising or loweringan index by
contracting with the first (rather than the second) index of anεsymbol.
Comparing with

γμ=
(
0 σeμa ̇
̄σμea ̇ 0
)
, (36.39)
we see that
C−^1 γμC=−(γμ)T. (36.40)
Now let us return to the Majorana field, eq. (36.10). It is obvious that a
Majorana field is its own charge conjugate, that is, ΨC= Ψ. This condition
is analogous to the conditionφ†=φthat is satisfied by a real scalar field.
A Dirac field, with its U(1) symmetry, is analogous to a complex scalar
field, while a Majorana field, which has no U(1) symmetry, is analogous to
a real scalar field.
We can write our original lagrangian for a single left-handed spinor field,
eq. (36.2), in terms of a Majorana field, eq. (36.10), by retracing eqs. (36.20–
36.28) withχ→ψandξ→ψ. The result is

L=i 2 Ψγμ∂μΨ−^12 mΨΨ. (36.41)
However, we cannot yet derive the equation of motion from eq.(36.41)
because it does not yet incorporate the Majorana condition ΨC= Ψ. To
remedy this, we use eq. (36.36) to write the Majorana condition Ψ =CΨT
asΨ = ΨTC. Then we can replaceΨ in eq. (36.41) by ΨTCto get

L=i 2 ΨTCγμ∂μΨ−^12 mΨTCΨ. (36.42)
The equation of motion that follows from this lagrangian is once again the
Dirac equation.

36: Lagrangians for Spinor Fields 232

We can also recover the Weyl components of a Dirac or Majoranafield
by means of a suitable projection matrix. Define

γ 5 ≡
(
−δac 0
0 +δa ̇c ̇
)
, (36.43)
where the subscript 5 is simply part of the traditional name of this matrix,
rather than the value of some index. Then we can define left andright
projection matrices

PL≡^12 (1−γ 5 ) =
(
δac 0
0 0
)
,
PR≡^12 (1 +γ 5 ) =
(
0 0
0 δa ̇c ̇
)
. (36.44)

Thus we have, for a Dirac field,

PLΨ =
(
χc
0
)
,
PRΨ =
(
0
ξ†c ̇
)
. (36.45)

The matrixγ 5 can also be expressed as

γ 5 =iγ^0 γ^1 γ^2 γ^3
=− 24 iεμνρσγμγνγργσ, (36.46)
whereε 0123 =−1.
Finally, let us consider the behavior of a Dirac or Majorana field under
a Lorentz transformation. Recall that left- and right-handed spinor fields
transform according to

U(Λ)−^1 ψa(x)U(Λ) =L(Λ)acψc(Λ−^1 x), (36.47)
U(Λ)−^1 ψ†a ̇(x)U(Λ) =R(Λ)a ̇c ̇ψ†c ̇(Λ−^1 x), (36.48)
where, for an infinitesimal transformation Λμν=δμν+δωμν,

L(1+δω)ac=δac+ 2 iδωμν(SLμν)ac, (36.49)
R(1+δω)a ̇c ̇=δa ̇c ̇+ 2 iδωμν(SRμν)a ̇c ̇, (36.50)
36: Lagrangians for Spinor Fields 233

and where

(SLμν)ac= +i 4 (σμ ̄σν−σν ̄σμ)ac, (36.51)
(SRμν)a ̇c ̇ =−i 4 ( ̄σμσν− ̄σνσμ)a ̇c ̇. (36.52)
From these formulae, and the definition ofγμ, eq. (36.7), we can see that

i
4 [γ
μ,γν] =
(
+(SLμν)ac 0
0 −(SμνR )a ̇c ̇
)
≡Sμν. (36.53)
Then, for either a Dirac or Majorana field Ψ, we can write

U(Λ)−^1 Ψ(x)U(Λ) =D(Λ)Ψ(Λ−^1 x), (36.54)
where, for an infinitesimal transformation, the 4×4 matrixD(Λ) is

D(1+δω) = 1 + 2 iδωμνSμν, (36.55)
withSμνgiven by eq. (36.53). The minus sign in front ofSμνR in eq. (36.53)
is compensated by the switch from ac ̇c ̇ contraction in eq. (36.50) to ac ̇c ̇
contraction in eq. (36.54).

Problems
36.1) Using the results of problem 2.9, show that, for a rotation by an angle
θabout thezaxis, we have

D(Λ) = exp(−iθS^12 ), (36.56)
and that, for a boost by rapidityηin thezdirection, we have
D(Λ) = exp(+iηS^30 ). (36.57)
36.2) Verify that eq. (36.46) is consistent with eq. (36.43).

36.3) a) Prove theFierz identities

(χ† 1 σ ̄μχ 2 )(χ† 3 σ ̄μχ 4 ) =−2(χ† 1 χ† 3 )(χ 2 χ 4 ), (36.58)
(χ† 1 σ ̄μχ 2 )(χ† 3 σ ̄μχ 4 ) = (χ† 1 ̄σμχ 4 )(χ† 3 ̄σμχ 2 ). (36.59)
b) Define the Dirac fields
Ψi≡
(
χi
ξ†i
)
, ΨCi≡
(
ξi
χ†i
)
. (36.60)

36: Lagrangians for Spinor Fields 234

Use eqs. (36.58) and (36.59) to prove the Dirac form of the Fierz
identities,
(Ψ 1 γμPLΨ 2 )(Ψ 3 γμPLΨ 4 ) =−2(Ψ 1 PRΨC 3 )(ΨC 4 PLΨ 2 ), (36.61)
(Ψ 1 γμPLΨ 2 )(Ψ 3 γμPLΨ 4 ) = (Ψ 1 γμPLΨ 4 )(Ψ 3 γμPLΨ 2 ). (36.62)
c) By writing both sides out in terms of Weyl fields, show that
Ψ 1 γμPRΨ 2 =−ΨC 2 γμPLΨC 1 , (36.63)
Ψ 1 PLΨ 2 = +ΨC 2 PLΨC 1 , (36.64)
Ψ 1 PRΨ 2 = +ΨC 2 PRΨC 1. (36.65)
Combining eqs. (36.63–36.65) with eqs. (36.61–36.62) yields more use-
ful forms of the Fierz identities.
36.4) Consider a fieldφA(x) in an unspecified representation of the Lorentz
group, indexed byA, that obeys

U(Λ)−^1 φA(x)U(Λ) =LAB(Λ)φB(Λ−^1 x). (36.66)
For an infinitesimal transformation,
LAB(1+δω) =δAB+ 2 iδωμν(Sμν)AB. (36.67)
a) Following the procedure of section 22, show that the energy-momentum
tensor is
Tμν=gμνL−
∂L
∂(∂μφA)
∂νφA. (36.68)
b) Show that the Noether current corresponding to a Lorentz trans-
formation is
Mμνρ=xνTμρ−xρTμν+Bμνρ, (36.69)
where
Bμνρ≡−i
∂L
∂(∂μφA)
(Sνρ)ABφB. (36.70)
c) Use the conservation laws∂μTμν = 0 and∂μMμνρ= 0 to show
that
Tνρ−Tρν+∂μBμνρ= 0. (36.71)
d) Define theimproved energy-momentum tensororBelinfante tensor
Θμν≡Tμν+^12 ∂ρ(Bρμν−Bμρν−Bνρμ). (36.72)
36: Lagrangians for Spinor Fields 235

Show that Θμν is symmetric: Θμν = Θνμ. Also show that Θμν is
conserved,∂μΘμν= 0, and that
∫
d^3 xΘ^0 ν =
∫
d^3 xT^0 ν=Pν, where
Pνis the energy-momentum four-vector. (In general relativity, it is
the Belinfante tensor that couples to gravity.)
e) Show that the improved tensor
Ξμνρ≡xνΘμρ−xρΘμν (36.73)
obeys∂μΞμνρ= 0, and that
∫
d^3 xΞ^0 νρ=
∫
d^3 xM^0 νρ=Mνρ, where
Mνρare the Lorentz generators.
f) Compute Θμνfor a left-handed Weyl field withLgiven by eq. (36.2),
and for a Dirac field withLgiven by eq. (36.28).
36.5)Symmetries of fermion fields. (Prerequisite: 24.) Consider a theory
withNmassless Weyl fieldsψj,

L=iψj†σμ∂μψj, (36.74)
where the repeated indexj is summed. This lagrangian is clearly
invariant under the U(N) transformation,
ψj→Ujkψk, (36.75)
where U is a unitary matrix. State the invariance group for the
following cases:
a)NWeyl fields with a common massm,
L=iψj†σμ∂μψj−^12 m(ψjψj+ψj†ψ†j). (36.76)
b)Nmassless Majorana fields,
L= 2 iΨTjCγμ∂μΨj. (36.77)
c)NMajorana fields with a common massm,
L= 2 iΨTjCγμ∂μΨj−^12 mΨTjCΨj. (36.78)
d)Nmassless Dirac fields,
L=iΨjγμ∂μΨj. (36.79)
e)NDirac fields with a common massm,
L=iΨjγμ∂μΨj−mΨjΨj. (36.80)
37: Canonical Quantization of Spinor Fields I 236

37 Canonical Quantization of Spinor Fields I (36)
Prerequisite: 36
Consider a left-handed Weyl fieldψwith lagrangian

L=iψ†σ ̄μ∂μψ−^12 m(ψψ+ψ†ψ†). (37.1)
The canonically conjugate momentum to the fieldψa(x) is then^1

πa(x)≡
∂L
∂(∂ 0 ψa(x))
=iψ†a ̇(x) ̄σ0 ̇aa. (37.2)
The hamiltonian is

H=πa∂ 0 ψa−L
=iψ†a ̇ ̄σ0 ̇aaψa−L
=−iψ† ̄σi∂iψ+^12 m(ψψ+ψ†ψ†). (37.3)
The appropriate canonicalanticommutationrelations are

{ψa(x,t),ψc(y,t)}= 0, (37.4)
{ψa(x,t),πc(y,t)}=iδacδ^3 (x−y). (37.5)
Substituting in eq. (37.2) forπc, we get

{ψa(x,t),ψc† ̇(y,t)} ̄σ0 ̇cc=δacδ^3 (x−y). (37.6)
Then, using ̄σ^0 =σ^0 =I, we have

{ψa(x,t),ψc† ̇(y,t)}=σ^0 ac ̇δ^3 (x−y), (37.7)
or, equivalently,

{ψa(x,t),ψ†c ̇(y,t)}= ̄σ0 ̇caδ^3 (x−y). (37.8)
We can also translate this into four-component notation foreither a
Dirac or a Majorana field. A Dirac field is defined in terms of twoleft-
handed Weyl fieldsχandξvia

Ψ≡
(
χc
ξ†c ̇
)
. (37.9)

(^1) Here we gloss over a subtlety about differentiating with respect to an anticommuting
object; we will take up this topic in section 44, and for now simply assume that eq. (37.2)
is correct.

37: Canonical Quantization of Spinor Fields I 237

We also define
Ψ≡Ψ†β= (ξa, χ†a ̇), (37.10)

where

β≡
(
0 δa ̇c ̇
δac 0
)
. (37.11)

The lagrangian is

L=iχ† ̄σμ∂μχ+iξ†σ ̄μ∂μξ−m(χξ+ξ†χ†)
=iΨγμ∂μΨ−mΨΨ. (37.12)
The fieldsχandξeach obey the canonical anticommutation relations of
eq. (37.5). This translates into

{Ψα(x,t),Ψβ(y,t)}= 0, (37.13)
{Ψα(x,t),Ψβ(y,t)}= (γ^0 )αβδ^3 (x−y), (37.14)
whereαandβare four-component spinor indices, and

γμ≡
(
0 σμac ̇
σ ̄μac ̇ 0
)
. (37.15)

Eqs. (37.13) and (37.14) can also be derived directly from the four-component
form of the lagrangian, eq. (37.12), by noting that the canonically conjugate
momentum to the field Ψ is∂L/∂(∂ 0 Ψ) =iΨγ^0 , and that (γ^0 )^2 = 1.
A Majorana field is defined in terms of a single left-handed Weyl field
ψvia

Ψ≡
(
ψc
ψ†c ̇
)
. (37.16)

We also define
Ψ≡Ψ†β= (ψa, ψa† ̇). (37.17)

A Majorana field obeys the Majorana condition

Ψ = ΨTC, (37.18)
where

C ≡
(
−εac 0
0 −εa ̇c ̇
)
(37.19)
is the charge conjugation matrix. The lagrangian is

L=iψ†σ ̄μ∂μψ−^12 m(ψψ+ψ†ψ†)
= 2 iΨγμ∂μΨ−^12 mΨΨ
= 2 iΨTCγμ∂μΨ−^12 mΨTCΨ. (37.20)
37: Canonical Quantization of Spinor Fields I 238

The fieldψobeys the canonical anticommutation relations of eq. (37.5).
This translates into

{Ψα(x,t),Ψβ(y,t)}= (Cγ^0 )αβδ^3 (x−y), (37.21)
{Ψα(x,t),Ψβ(y,t)}= (γ^0 )αβδ^3 (x−y), (37.22)
whereαandβare four-component spinor indices. To derive eqs. (37.21) and
(37.22) directly from the four-component form of the lagrangian, eq. (37.20),
requires new formalism for the quantization ofconstrained systems. This is
because the canonically conjugate momentum to the field Ψ is∂L/∂(∂ 0 Ψ) =
i
2 Ψ

TCγ (^0) , and this is linearly related to Ψ itself; this relation constitutes a
constraint that must be solved before imposition of the anticommutation
relations. In this case, solving the constraint simply returns us to the Weyl
formalism with which we began.
The equation of motion that follows from either eq. (37.12) or eq. (37.20)
is the Dirac equation,
(−i∂/+m)Ψ = 0. (37.23)
Here we have introduced theFeynman slash: given any four-vectoraμ, we
define
/a≡aμγμ. (37.24)
To solve the Dirac equation, we first note that if we act on it with
i/∂+m, we get
0 = (i∂/+m)(−i∂/+m)Ψ
= (/∂/∂+m^2 )Ψ
= (−∂^2 +m^2 )Ψ. (37.25)
Here we have used
/a/a=aμaνγμγν
=aμaν
(
1
2 {γ
μ,γν}+ 1
2 [γ
μ,γν]
)
=aμaν
(
−gμν+^12 [γμ,γν]
)
=−aμaνgμν+ 0
=−a^2. (37.26)
From eq. (37.25), we see that Ψ obeys the Klein-Gordon equation. There-
fore, the Dirac equation has plane-wave solutions. Let us consider a specific
solution of the form
Ψ(x) =u(p)eipx+v(p)e−ipx. (37.27)

37: Canonical Quantization of Spinor Fields I 239

wherep^0 =ω ≡(p^2 +m^2 )^1 /^2 , andu(p) andv(p) are four-component
constant spinors. Plugging eq. (37.27) into the eq. (37.23), we get

(/p+m)u(p)eipx+ (−p/+m)v(p)e−ipx= 0. (37.28)
Thus we require

(/p+m)u(p) = 0,
(−p/+m)v(p) = 0. (37.29)
Each of these equations has two linearly independent solutions that we
will callu±(p) andv±(p); their detailed properties will be worked out in
the next section. The general solution of the Dirac equationcan then be
written as

Ψ(x) =
∑
s=±
∫
̃dp
[
bs(p)us(p)eipx+d†s(p)vs(p)e−ipx
]
, (37.30)
where the integration measure is as usual

dp ̃≡ d
(^3) p
(2π)^32 ω

. (37.31)
Problems
37.1) Verify that eqs. (37.13) and (37.14) follow from eqs. (37.4) and (37.5).

38: Spinor Technology 240

38 Spinor Technology (37)
Prerequisite: 37
The four-component spinorsus(p) andvs(p) obey the equations

(/p+m)us(p) = 0,
(−p/+m)vs(p) = 0. (38.1)
Each of these equations has two solutions, which we label vias= + and
s=−. Form 6 = 0, we can go to the rest frame,p= 0. We will then
distinguish the two solutions by the eigenvalue of the spin matrix

Sz=i 4 [γ^1 ,γ^2 ] =i 2 γ^1 γ^2 =
( 1
2 σ^30
0 12 σ 3
)
. (38.2)

Specifically, we will require

Szu±( 0 ) =±^12 u±( 0 ),
Szv±( 0 ) =∓^12 v±( 0 ). (38.3)
The reason for the opposite sign for thevspinor is that this choice results
in

[Jz,b†±( 0 )] =±^12 b†±( 0 ),
[Jz,d†±( 0 )] =±^12 d†±( 0 ), (38.4)
whereJzis thezcomponent of the angular momentum operator. Eq. (38.4)
implies thatb†+( 0 ) andd†+( 0 ) each creates a particle with spin up along the
zaxis. We will verify eq. (38.4) in problem 39.2.
Forp= 0 , we have /p=−mγ^0 , where

γ^0 =
(
0 I
I 0
)
. (38.5)

Eqs. (38.1) and (38.3) are then easy to solve. Choosing (for later conve-
nience) a specific normalization and phase for each ofu±( 0 ) andv±( 0 ), we
get

u+( 0 ) =
√
m



1
0
1
0


, u−(^0 ) =
√
m



0
1
0
1


,
v+( 0 ) =
√
m



0
1
0
− 1


, v−(^0 ) =
√
m



− 1
0
1
0


. (38.6)
38: Spinor Technology 241

For later use we also compute the barred spinors

us(p)≡u†s(p)β ,
vs(p)≡vs†(p)β , (38.7)
where

β=
(
0 I
I 0
)
(38.8)
satisfies
βT=β†=β−^1 =β. (38.9)

We get

u+( 0 ) =
√
m(1, 0 , 1 ,0),
u−( 0 ) =
√
m(0, 1 , 0 ,1),
v+( 0 ) =
√
m(0,− 1 , 0 ,1),
v−( 0 ) =
√
m(1, 0 ,− 1 ,0). (38.10)
We can now find the spinors corresponding to an arbitrary three-momentum
pby applying tous( 0 ) andvs( 0 ) the matrixD(Λ) that corresponds to an
appropriate boost. This is given by

D(Λ) = exp(iηˆp·K), (38.11)
wherepˆ is a unit vector in thepdirection,Kj = 4 i[γj,γ^0 ] = 2 iγjγ^0 is
the boost matrix, andη≡sinh−^1 (|p|/m) is therapidity(see problem 2.9).
Thus we have

us(p) = exp(iηpˆ·K)us( 0 ),
vs(p) = exp(iηpˆ·K)vs( 0 ). (38.12)
We also have

us(p) =us( 0 ) exp(−iηpˆ·K),
vs(p) =vs( 0 ) exp(−iηpˆ·K). (38.13)
This follows fromKj=Kj, where for any general combination of gamma
matrices,
A≡βA†β. (38.14)

In particular, it turns out that

γμ=γμ,
Sμν=Sμν,
iγ 5 =iγ 5 ,
γμγ 5 =γμγ 5 ,
iγ 5 Sμν=iγ 5 Sμν. (38.15)
38: Spinor Technology 242

The barred spinors satisfy the equations

us(p)(/p+m) = 0,
vs(p)(−p/+m) = 0. (38.16)
It is not very hard to work outus(p) andvs(p) from eq. (38.12), but
it is even easier to use various tricks that will sidestep anyneed for the
explicit formulae. Consider, for example, us′(p)us(p); from eqs. (38.12)
and (38.13), we see thatus′(p)us(p) = us′( 0 )us( 0 ), and this is easy to
compute from eqs. (38.6) and (38.10). We find

us′(p)us(p) = +2mδs′s,
vs′(p)vs(p) =− 2 mδs′s,
us′(p)vs(p) = 0,
vs′(p)us(p) = 0. (38.17)
Also useful are theGordon identities,

2 mus′(p′)γμus(p) =us′(p′)
[
(p′+p)μ− 2 iSμν(p′−p)ν
]
us(p),
− 2 mvs′(p′)γμvs(p) =vs′(p′)
[
(p′+p)μ− 2 iSμν(p′−p)ν
]
vs(p). (38.18)
To derive them, start with

γμp/=^12 {γμ,p/}+^12 [γμ,p/] =−pμ− 2 iSμνpν, (38.19)
p/′γμ=^12 {γμ,p/′}−^12 [γμ,p/′] =−p′μ+ 2iSμνp′ν. (38.20)
Add eqs. (38.19) and (38.20), sandwich them betweenu′anduspinors (or
v′andvspinors), and use eqs. (38.1) and (38.16). An important special
case isp′=p; then, using eq. (38.17), we find

us′(p)γμus(p) = 2pμδs′s,
vs′(p)γμvs(p) = 2pμδs′s. (38.21)
With a little more effort, we can also show

us′(p)γ^0 vs(−p) = 0,
vs′(p)γ^0 us(−p) = 0. (38.22)
We will need eqs. (38.21) and (38.22) in the next section.
Consider now the spin sums

∑
s=±us(p)us(p) and
∑
s=±vs(p)vs(p),
each of which is a 4×4 matrix. The sum over eigenstates ofSzshould
remove any memory of the spin-quantization axis, and so the result should

38: Spinor Technology 243

be expressible in terms of the four-vectorpμand various gamma matrices,
with all vector indices contracted. In the rest frame, /p=−mγ^0 , and it is
easy to check that

∑
s=±us(^0 )us(^0 ) =mγ^0 +mand
∑
s=±vs(^0 )vs(^0 ) =
mγ^0 −m. We therefore conclude that
∑
s=±

us(p)us(p) =−p/+m ,
∑
s=±
vs(p)vs(p) =−p/−m. (38.23)
We will make extensive use of eq. (38.23) when we calculate scattering cross
sections for spin-one-half particles.
From eq. (38.23), we can getu+(p)u+(p), etc, by applying appropriate
spin projection matrices. In the rest frame, we have

1
2 (1 + 2sSz)us′(^0 ) =δss′us′(^0 ),
1
2 (1−^2 sSz)vs′(^0 ) =δss′vs′(^0 ). (38.24)
In order to boost these projection matrices to a more generalframe, we
first recall that

γ 5 ≡iγ^0 γ^1 γ^2 γ^3 =
(
−I 0
0 I
)
. (38.25)

This allows us to writeSz= 2 iγ^1 γ^2 asSz=−^12 γ 5 γ^3 γ^0. In the rest frame,
we can writeγ^0 as−p/m/ , andγ^3 as /z, wherezμ= (0,ˆz); thus we have

Sz= 21 mγ 5 /zp ./ (38.26)
Now we can boostSzto any other frame simply by replacing /zand /pwith
their values in that frame. (Note that, in any frame,zμsatisfiesz^2 = 1 and
z·p= 0.) Boosting eq. (38.24) then yields

1
2 (1−sγ^5 /z)us′(p) =δss′us′(p),
1
2 (1−sγ^5 /z)vs′(p) =δss′vs′(p), (38.27)
where we have used eq. (38.1) to eliminate /p. Combining eqs. (38.23) and
(38.27) we get

us(p)us(p) =^12 (1−sγ 5 /z)(−p/+m),
vs(p)vs(p) =^12 (1−sγ 5 /z)(−p/−m). (38.28)
It is interesting to consider the extreme relativistic limit of this formula.
Let us take the three-momentum to be in thezdirection, so that it is
parallel to the spin-quantization axis. The component of the spin in the

38: Spinor Technology 244

direction of the three-momentum is called the helicity. A fermion with
helicity +1/2 is said to beright-handed, and a fermion with helicity− 1 / 2
is said to beleft-handed. For rapidityη, we have
1
mp

μ= (coshη, 0 , 0 ,sinhη),
zμ= (sinhη, 0 , 0 ,coshη). (38.29)
The first equation is simply the definition ofη, and the second follows from
z^2 = 1 andp·z= 0 (along with the knowledge that a boost of a four-vector
in thezdirection does not change itsxandycomponents). In the limit of
largeη, we see that
zμ=m^1 pμ+O(e−η). (38.30)

Hence, in eq. (38.28), we can replace /zwith /p/m, and then use the matrix
relation (/p/m)(−p/±m) =∓(−p/±m), which holds forp^2 =−m^2. For
consistency, we should then also drop themrelative to /p, since it is down
by a factor ofO(e−η). We get

us(p)us(p)→^12 (1 +sγ 5 )(−p/),
vs(p)vs(p)→^12 (1−sγ 5 )(−p/). (38.31)
The spinor corresponding to a right-handed fermion (helicity +1/2) is
u+(p) for a b-type particle and v−(p) for a d-type particle. According
to eq. (38.31), either of these is projected by^12 (1 +γ 5 ) = diag(0, 0 , 1 ,1)
onto the lower two components only. In terms of the Dirac fieldΨ(x), this
is the part that corresponds to the right-handed Weyl field. Similarly, left-
handed fermions are projected (in the extreme relativisticlimit) onto the
upper two spinor components only, corresponding to the left-handed Weyl
field.
The case of a massless particle follows from the extreme relativistic limit
of a massive particle. In particular, eqs. (38.1), (38.16),(38.17), (38.21),
(38.22), and (38.23) are all valid withm = 0, and eq. (38.31) becomes
exact.
Finally, for our discussion of parity, time reversal, and charge conjuga-
tion in section 40, we will need a number of relationships among theuand
vspinors. First, note thatβus( 0 ) = +us( 0 ) andβvs( 0 ) =−vs( 0 ). Also,
βKj=−Kjβ. We then have

us(−p) = +βus(p),
vs(−p) =−βvs(p). (38.32)
Next, we need the charge conjugation matrix

C=



0 −1 0 0
+1 0 0 0
0 0 0 +1
0 0 −1 0


. (38.33)
38: Spinor Technology 245

which obeys
CT=C†=C−^1 =−C, (38.34)
βC=−Cβ , (38.35)
C−^1 γμC=−(γμ)T. (38.36)

Using eqs. (38.6), (38.10), and (38.33), we can show thatCus( 0 )T=vs( 0 )
andCvs( 0 )T=us( 0 ). Also, eq. (38.36) impliesC−^1 KjC=−(Kj)T. From
this we can conclude that

Cus(p)T=vs(p),
Cvs(p)T=us(p). (38.37)
Taking the complex conjugate of eq. (38.37), and usinguT∗=u†=βu, we
get

u∗s(p) =Cβvs(p),
vs∗(p) =Cβus(p). (38.38)
Next, note thatγ 5 us( 0 ) = +sv−s( 0 ) andγ 5 vs( 0 ) =−su−s( 0 ), and that
γ 5 Kj=Kjγ 5. Therefore

γ 5 us(p) = +sv−s(p),
γ 5 vs(p) =−su−s(p). (38.39)
Combining eqs. (38.32), (38.38), and (38.39) results in

u∗−s(−p) =−sCγ 5 us(p),
v−∗s(−p) =−sCγ 5 vs(p). (38.40)
We will need eq. (38.32) in our discussion of parity, eq. (38.37) in our dis-
cussion of charge conjugation, and eq. (38.40) in our discussion of time
reversal.

Problems
38.1) Use eq. (38.12) to computeus(p) andvs(p) explicity. Hint: show
that the matrix 2iˆp·Khas eigenvalues±1, and that, for any matrix
A with eigenvalues ±1, ecA = (coshc) + (sinhc)A, wherecis an
arbitrary complex number.

38.2) Verify eq. (38.15).

38.3) Verify eq. (38.22).

38.4) Derive the Gordon identities

us′(p′)
[
(p′+p)μ− 2 iSμν(p′−p)ν
]
γ 5 us(p) = 0,
vs′(p′)
[
(p′+p)μ− 2 iSμν(p′−p)ν
]
γ 5 vs(p) = 0. (38.41)
39: Canonical Quantization of Spinor Fields II 246

39 Canonical Quantization of Spinor Fields II (38)
II
Prerequisite: 38
A Dirac field Ψ with lagrangian

L=iΨ/∂Ψ−mΨΨ (39.1)
obeys the canonical anticommutation relations

{Ψα(x,t),Ψβ(y,t)}= 0, (39.2)
{Ψα(x,t),Ψβ(y,t)}= (γ^0 )αβδ^3 (x−y), (39.3)
and has the Dirac equation

(−i∂/+m)Ψ = 0 (39.4)
as its equation of motion. The general solution is

Ψ(x) =
∑
s=±
∫
dp ̃
[
bs(p)us(p)eipx+d†s(p)vs(p)e−ipx
]
, (39.5)
wherebs(p) andd†s(p) are operators; the properties of the four-component
spinorsus(p) andvs(p) were belabored in the previous section.
Let us expressbs(p) andd†s(p) in terms of Ψ(x) andΨ(x). We begin
with
∫
d^3 x e−ipxΨ(x) =

∑
s′=±
[
1
2 ωbs′(p)us′(p) +
1
2 ωe
2 iωtd†
s′(−p)vs′(−p)
]
.
(39.6)
Next, multiply on the left byus(p)γ^0 , and useus(p)γ^0 us′(p) = 2ωδss′and
us(p)γ^0 vs′(−p) = 0 from section 38. The result is

bs(p) =
∫
d^3 x e−ipxus(p)γ^0 Ψ(x). (39.7)
Note thatbs(p) is time independent.
To getb†s(p), take the hermitian conjugate of eq. (39.7), using
[
us(p)γ^0 Ψ(x)

]†
=us(p)γ^0 Ψ(x)
=Ψ(x)γ^0 us(p)
=Ψ(x)γ^0 us(p), (39.8)
where, for any general combination of gamma matricesA,

A≡βA†β. (39.9)
39: Canonical Quantization of Spinor Fields II 247

Thus we find
b†s(p) =

∫
d^3 x eipxΨ(x)γ^0 us(p). (39.10)
To extractd†s(p) from Ψ(x), we start with
∫
d^3 x eipxΨ(x) =
∑
s′=±
[
1
2 ωe
− 2 iωtb
s′(−p)us′(−p) + 21 ωd
†
s′(p)vs′(p)
]
.
(39.11)
Next, multiply on the left byvs(p)γ^0 , and usevs(p)γ^0 vs′(p) = 2ωδss′and
vs(p)γ^0 us′(−p) = 0 from section 38. The result is

d†s(p) =
∫
d^3 x eipxvs(p)γ^0 Ψ(x). (39.12)
To getds(p), take the hermitian conjugate of eq. (39.12), which yields

ds(p) =
∫
d^3 x e−ipxΨ(x)γ^0 vs(p). (39.13)
Next, let us work out the anticommutation relations of thebanddop-
erators (and their hermitian conjugates). From eq. (39.2),it is immediately
clear that

{bs(p),bs′(p′)}= 0,
{ds(p),ds′(p′)}= 0,
{bs(p),d†s′(p′)}= 0, (39.14)
because these involve only the anticommutator of Ψ with itself, and this
vanishes. Of course, hermitian conjugation also yields

{b†s(p),b†s′(p′)}= 0,
{d†s(p),d†s′(p′)}= 0,
{b†s(p),ds′(p′)}= 0. (39.15)
Now consider
{bs(p),b†s′(p′)}=
∫
d^3 xd^3 y e−ipx+ip
′y
us(p)γ^0 {Ψ(x),Ψ(y)}γ^0 us′(p′)
=
∫
d^3 xe−i(p−p
′)x
us(p)γ^0 γ^0 γ^0 us′(p′)
= (2π)^3 δ^3 (p−p′)us(p)γ^0 us′(p)
= (2π)^3 δ^3 (p−p′) 2ωδss′. (39.16)
In the first line, we are free to setx^0 =y^0 becausebs(p) andb†s′(p′) are
actually time independent. In the third, we used (γ^0 )^2 = 1, and in the
fourth,us(p)γ^0 us′(p) = 2ωδss′.

39: Canonical Quantization of Spinor Fields II 248

Similarly,
{d†s(p),ds′(p′)}=
∫
d^3 xd^3 y eipx−ip
′y
vs(p)γ^0 {Ψ(x),Ψ(y)}γ^0 vs′(p′)
=
∫
d^3 xei(p−p
′)x
vs(p)γ^0 γ^0 γ^0 vs′(p′)
= (2π)^3 δ^3 (p−p′)vs(p)γ^0 vs′(p)
= (2π)^3 δ^3 (p−p′) 2ωδss′. (39.17)
And finally,

{bs(p),ds′(p′)}=
∫
d^3 xd^3 y e−ipx−ip
′y
us(p)γ^0 {Ψ(x),Ψ(y)}γ^0 vs′(p′)
=
∫
d^3 xe−i(p+p
′)x
us(p)γ^0 γ^0 γ^0 vs′(p′)
= (2π)^3 δ^3 (p+p′)us(p)γ^0 vs′(−p)
= 0. (39.18)
According to the discussion in section 3, eqs. (39.14–39.18) are exactly what
we need to describe the creation and annihilation of fermions. In this case,
we have two different kinds:b-type andd-type, each with two possible spin
states,s= + ands=−.
Next, let us evaluate the hamiltonian

H=
∫
d^3 xΨ(−iγi∂i+m)Ψ (39.19)
in terms of thebanddoperators. We have

(−iγi∂i+m)Ψ =
∑
s=±
∫
dp ̃
(
−iγi∂i+m
)(
bs(p)us(p)eipx
+d†s(p)vs(p)e−ipx
)
=
∑
s=±
∫
dp ̃
[
bs(p)(+γipi+m)us(p)eipx
+d†s(p)(−γipi+m)vs(p)e−ipx
]
=
∑
s=±
∫
dp ̃
[
bs(p)(γ^0 ω)us(p)eipx
+d†s(p)(−γ^0 ω)vs(p)e−ipx
]
. (39.20)

Therefore

H=
∑
s,s′
∫
̃dp ̃dp′d^3 x
(
b†s′(p′)us′(p′)e−ip
′x
+ds′(p′)vs′(p′)eip
′x)
39: Canonical Quantization of Spinor Fields II 249

×ω
(
bs(p)γ^0 us(p)eipx−d†s(p)γ^0 vs(p)e−ipx
)
=
∑
s,s′
∫
̃dp ̃dp′d^3 x ω
[
b†s′(p′)bs(p)us′(p′)γ^0 us(p)e−i(p
′−p)x
−b†s′(p′)d†s(p)us′(p′)γ^0 vs(p)e−i(p
′+p)x
+ds′(p′)bs(p)vs′(p′)γ^0 us(p)e+i(p
′+p)x
−ds′(p′)d†s(p)vs′(p′)γ^0 vs(p)e+i(p
′−p)x]
=
∑
s,s′
∫
̃dp^1
2
[
b†s′(p)bs(p)us′(p)γ^0 us(p)
−b†s′(−p)d†s(p)us′(−p)γ^0 vs(p)e+2iωt
+ds′(−p)bs(p)vs′(−p)γ^0 us(p)e−^2 iωt
−ds′(p)d†s(p)vs′(p)γ^0 vs(p)
]
=
∑
s
∫
̃dp ω
[
b†s(p)bs(p)−ds(p)d†s(p)
]
. (39.21)

Using eq. (39.17), we can rewrite this as

H=
∑
s=±
∫
dp ω ̃
[
b†s(p)bs(p) +d†s(p)ds(p)
]
− 4 E 0 V , (39.22)
whereE 0 =^12 (2π)−^3

∫
d^3 k ωis the zero-point energy per unit volume that
we found for a real scalar field in section 3, andV = (2π)^3 δ^3 ( 0 ) =

∫
d^3 x
is the volume of space. That the zero-point energy is negative rather than
positive is characteristic of fermions; that it is larger inmagnitude by a
factor of four is due to the four types of particles that are associated with a
Dirac field. We can cancel off this constant energy by including a constant
term Ω 0 =− 4 E 0 in the original lagrangian density; from here on, we will
assume that this has been done.
The ground state of the hamiltonian (39.22) is thevacuum state | 0 〉
that is annihilated by everybs(p) andds(p),

bs(p)| 0 〉=ds(p)| 0 〉= 0. (39.23)
Then, we can interpret theb†s(p) operator as creating ab-type particle
with momentump, energyω= (p^2 +m^2 )^1 /^2 , and spinSz=^12 s, and the
d†s(p) operator as creating ad-type particle with the same properties. The
b-type andd-type particles are distinguished by the value of the charge
Q=

∫
d^3 xj^0 , wherejμ=ΨγμΨ is the Noether current associated with the
invariance ofLunder the U(1) transformation Ψ→e−iαΨ,Ψ→e+iαΨ.

39: Canonical Quantization of Spinor Fields II 250

Following the same procedure that we used for the hamiltonian, we can
show that

Q=
∫
d^3 xΨγ^0 Ψ
=
∑
s=±
∫
̃dp
[
b†s(p)bs(p) +ds(p)d†s(p)
]
=
∑
s=±
∫
̃dp
[
b†s(p)bs(p)−d†s(p)ds(p)
]
+ constant. (39.24)
Thus the conserved chargeQcounts the total number ofb-type particles
minus the total number ofd-type particles. (We are free to shift the overall
value ofQto remove the constant term, and so we shall.) In quantum
electrodynamics, we will identify theb-type particles as electrons and the
d-type particles as positrons.
Now consider a Majorana field Ψ with lagrangian

L= 2 iΨTC/∂Ψ−^12 mΨTCΨ. (39.25)
The equation of motion for Ψ is once again the Dirac equation,and so the
general solution is once again given by eq. (39.5). However,Ψ must also
obey the Majorana condition Ψ =CΨT. Starting from the barred form of
eq. (39.5),

Ψ(x) =
∑
s=±
∫
̃dp
[
b†s(p)us(p)e−ipx+ds(p)vs(p)eipx
]
, (39.26)
we have

CΨT(x) =
∑
s=±
∫
̃dp
[
b†s(p)CuTs(p)e−ipx+ds(p)CvTs(p)eipx
]
. (39.27)

From section 38, we have

Cus(p)T=vs(p),
Cvs(p)T=us(p), (39.28)
and so

CΨT(x) =
∑
s=±
∫
dp ̃
[
b†s(p)vs(p)e−ipx+ds(p)us(p)eipx
]
. (39.29)

Comparing eqs. (39.5) and (39.29), we see that we will have Ψ =CΨTif

ds(p) =bs(p). (39.30)
39: Canonical Quantization of Spinor Fields II 251

Thus a free Majorana field can be written as

Ψ(x) =
∑
s=±
∫
dp ̃
[
bs(p)us(p)eipx+b†s(p)vs(p)e−ipx
]
. (39.31)

The anticommutation relations for a Majorana field,

{Ψα(x,t),Ψβ(y,t)}= (Cγ^0 )αβδ^3 (x−y), (39.32)
{Ψα(x,t),Ψβ(y,t)}= (γ^0 )αβδ^3 (x−y), (39.33)
can be used to show that

{bs(p),bs′(p′)}= 0,
{bs(p),b†s′(p′)}= (2π)^3 δ^3 (p−p′) 2ωδss′, (39.34)
as we would expect.
The hamiltonian for the Majorana field Ψ is

H=^12
∫
d^3 xΨTC(−iγi∂i+m)Ψ
=^12
∫
d^3 xΨ(−iγi∂i+m)Ψ, (39.35)
and we can work through the same manipulations that led to eq.(39.21); the
only differences are an extra overall factor of one-half, andds(p) =bs(p).
Thus we get

H=^12
∑
s=±
∫
̃dp ω
[
b†s(p)bs(p)−bs(p)b†s(p)
]
. (39.36)

Note that this would reduce to a constant if we tried to use commutators
rather than anticommutators in eq. (39.34), a reflection of the spin-statistics
theorem. Using eq. (39.34) as it is, we find

H=
∑
s=±
∫
dp ω b ̃ †s(p)bs(p)− 2 E 0 V. (39.37)
Again, we can (and will) cancel off the zero-point energy by including a
term Ω 0 =− 2 E 0 in the original lagrangian density.
The Majorana lagrangian has no U(1) symmetry. Thus there is no
associated charge, and only one kind of particle (with two possible spin
states).

Problems
39: Canonical Quantization of Spinor Fields II 252

39.1) Verify eq. (39.24).

39.2) Use [Ψ(x),Mμν] =−i(xμ∂ν−xν∂μ)Ψ(x) +SμνΨ(x), plus whatever
spinor identities you need, to show that

Jzb†s(pˆz)| 0 〉=^12 sb†s(pˆz)| 0 〉,
Jzd†s(pˆz)| 0 〉=^12 sd†s(pˆz)| 0 〉, (39.38)
wherep=pˆzis the three-momentum, andˆzis a unit vector in thez
direction.
39.3) Show that

U(Λ)−^1 b†s(p)U(Λ) =b†s(Λ−^1 p),
U(Λ)−^1 d†s(p)U(Λ) =d†s(Λ−^1 p), (39.39)
and hence that
U(Λ)|p,s,q〉=|Λp,s,q〉, (39.40)
where
|p,s,+〉 ≡b†s(p)| 0 〉,
|p,s,−〉 ≡d†s(p)| 0 〉 (39.41)
are single-particle states.
39.4)The spin-statistics theorem for spin-one-half particles.We will follow
the proof for spin-zero particles in section 4. We start withbs(p)
andb†s(p) as the fundamental objects; we take them to have either
commutation (−) or anticommutation (+) relations of the form

[bs(p),bs′(p′)]∓= 0,
[b†s(p),b†s′(p′)]∓= 0,
[bs(p),b†s′(p′)]∓= (2π)^32 ωδ^3 (p−p′)δss′. (39.42)
Define
Ψ+(x)≡
∑
s=±
∫
dpb ̃ s(p)us(p)eipx,
Ψ−(x)≡
∑
s=±
∫
dpb ̃ †s(p)vs(p)e−ipx. (39.43)
a) Show thatU(Λ)−^1 Ψ±(x)U(Λ) =D(Λ)Ψ±(Λ−^1 x).
39: Canonical Quantization of Spinor Fields II 253

b) Show that [Ψ+(x)]†= [Ψ−(x)]TCβ. Thus a hermitian interaction
term in the lagrangian must involve both Ψ+(x) and Ψ−(x).
c) Show that [Ψ+α(x),Ψ−β(y)]∓ 6 = 0 for (x−y)^2 >0.
d) Show that [Ψ+α(x),Ψ−β(y)]∓=−[Ψ+β(y),Ψ−α(x)]∓for (x−y)^2 >0.
e) Consider Ψ(x)≡Ψ+(x)+λΨ−(x), whereλis an arbitrary complex
number, and evaluate both [Ψα(x),Ψβ(y)]∓and [Ψα(x),Ψβ(y)]∓for
(x−y)^2 >0. Show these can both vanish if and only if|λ|= 1 and
we use anticommutators.
40: Parity, Time Reversal, and Charge Conjugation 254

40 Parity, Time Reversal, and Charge Conjugation (23, 39)
Conjugation
Prerequisite: 23, 39
Recall that, under a Lorentz transformation Λ implemented by the unitary
operatorU(Λ), a Dirac (or Majorana) field transforms as

U(Λ)−^1 Ψ(x)U(Λ) =D(Λ)Ψ(Λ−^1 x). (40.1)
For an infinitesimal transformation Λμν=δμν+δωμν, the matrixD(Λ) is
given by
D(1+δω) =I+ 2 iδωμνSμν, (40.2)

where the Lorentz generator matrices are

Sμν= 4 i[γμ,γν]. (40.3)
In this section, we will consider the two Lorentz transformations that cannot
be reached via a sequence of infinitesimal transformations away from the
identity: parity and time reversal. We begin with parity.
Define the parity transformation

Pμν= (P−^1 )μν=



+1
− 1
− 1
− 1


 (40.4)
and the corresponding unitary operator

P≡U(P). (40.5)
Now we have
P−^1 Ψ(x)P=D(P)Ψ(Px). (40.6)

The question we wish to answer is, what is the matrixD(P)?
First of all, if we make a second parity transformation, we get

P−^2 Ψ(x)P^2 =D(P)^2 Ψ(x), (40.7)
and it is tempting to conclude that we should haveD(P)^2 = 1, so that we
return to the original field. This is correct for scalar fields, since they are
themselves observable. With fermions, however, it takes aneven number
of fields to construct an observable. Therefore we need only require the
weaker conditionD(P)^2 =±1.

40: Parity, Time Reversal, and Charge Conjugation 255

We will also require the particle creation and annihilationoperators to
transform in a simple way. Because

P−^1 PP =−P, (40.8)
P−^1 JP = +J, (40.9)
wherePis the total three-momentum operator andJis the total angu-
lar momentum operator, a parity transformation should reverse the three-
momentum while leaving the spin direction unchanged. We therefore re-
quire

P−^1 b†s(p)P =η b†s(−p),
P−^1 d†s(p)P =η d†s(−p), (40.10)
whereηis a possible phase factor that (by the previous argument about
observables) should satisfyη^2 =±1. We could in principle assign different
phase factors to thebanddoperators, but we choose them to be the same so
that the parity transformation is compatible with the Majorana condition
ds(p) =bs(p). Writing the mode expansion of the free field

Ψ(x) =
∑
s=±
∫
dp ̃
[
bs(p)us(p)eipx+d†s(p)vs(p)e−ipx
]
, (40.11)
the parity transformation reads

P−^1 Ψ(x)P
=
∑
s=±
∫
̃dp
[(
P−^1 bs(p)P
)
us(p)eipx+
(
P−^1 d†s(p)P
)
vs(p)e−ipx
]
=
∑
s=±
∫
̃dp
[
η∗bs(−p)us(p)eipx+ηd†s(−p)vs(p)e−ipx
]
=
∑
s=±
∫
̃dp
[
η∗bs(p)us(−p)eipPx+ηd†s(p)vs(−p)e−ipPx
]
. (40.12)

In the last line, we have changed the integration variable frompto−p.
We now use a result from section 38, namely that

us(−p) = +βus(p),
vs(−p) =−βvs(p), (40.13)
where

β=
(
0 I
I 0
)
. (40.14)

40: Parity, Time Reversal, and Charge Conjugation 256

Then, if we chooseη=−i, eq. (40.12) becomes

P−^1 Ψ(x)P =
∑
s=±
∫
dp ̃
[
ibs(p)βus(p)eipPx+id†s(p)βvs(p)e−ipPx
]
=iβΨ(Px). (40.15)
Thus we see thatD(P) =iβ. (We could also have chosenη=i, resulting
inD(P) =−iβ; either choice is acceptable.)
The factor ofihas an interesting physical consequence. Consider a
state of an electron and positron with zero center-of-mass momentum,

|φ〉=
∫
dp φ ̃ (p)b†s(p)d†s′(−p)| 0 〉; (40.16)
hereφ(p) is the momentum-space wave function. Let us assume that the
vacuum is parity invariant: P| 0 〉=P−^1 | 0 〉=| 0 〉. Let us also assume that
the wave function has definite parity:φ(−p) = (−)ℓφ(p). Then, applying
the inverse parity operator on|φ〉, we get

P−^1 |φ〉=
∫
̃dp φ(p)
(
P−^1 b†s(p)P
)
(P−^1 d†s′(−p)P
)
P−^1 | 0 〉.
= (−i)^2
∫
dp φ ̃ (p)b†s(−p)d†
s′(p)|^0 〉
= (−i)^2
∫
dp φ ̃ (−p)b†s(p)d†
s′(−p)|^0 〉
=−(−)ℓ|φ〉. (40.17)
Thus, the parity of this state is opposite to that of its wave function; an
electron-positron pair has anintrinsic parity of−1. This also applies to a
pair of Majorana fermions. This influences the selection rules for fermion
pair annihilation in theories that conserve parity. (A pairof electrons also
has negative intrinsic parity, but this is less interestingbecause the electrons
are prevented from annihilating by charge conservation.)
Let us see what eq. (40.15) implies for the two Weyl fields thatcomprise
the Dirac field. Recalling that

Ψ =
(
χa
ξ†a ̇
)
, (40.18)
we see from eqs. (40.14) and (40.15) that

P−^1 χa(x)P =iξ†a ̇(Px),
P−^1 ξ†a ̇(x)P =iχa(Px). (40.19)
40: Parity, Time Reversal, and Charge Conjugation 257

Thus a parity transformation exchanges a left-handed field for a right-
handed one.
If we take the hermitian conjugate of eq. (40.19), then raisethe index on
one side while lowering it on the other (and remember that this introduces
a relative minus sign!), we get

P−^1 χ†a ̇(x)P =iξa(Px),
P−^1 ξa(x)P =iχ†a ̇(Px). (40.20)
Comparing eqs. (40.19) and (40.20), we see that they are compatible with
the Majorana conditionχa(x) =ξa(x).
Next we take up time reversal. Define the time-reversal transformation

Tμν= (T−^1 )μν=



− 1
+1
+1
+1


 (40.21)
and the corresponding operator

T≡U(T). (40.22)
Now we have
T−^1 Ψ(x)T=D(T)Ψ(Tx). (40.23)

The question we wish to answer is, what is the matrixD(T)?
As with parity, we can conclude thatD(T)^2 =±1, and we will require
the particle creation and annihilation operators to transform in a simple
way. Because

T−^1 PT =−P, (40.24)
T−^1 JT =−J, (40.25)
wherePis the total three-momentum operator andJis the total angu-
lar momentum operator, a time-reversal transformation should reverse the
direction of both the three-momentum and the spin. We therefore require

T−^1 b†s(p)T =ζsb†−s(−p),
T−^1 d†s(p)T =ζsd†−s(−p). (40.26)
This time we allow for possibles-dependence of the phase factor. Also,
we recall from section 23 thatT must be an antiunitary operator, so that

40: Parity, Time Reversal, and Charge Conjugation 258

T−^1 iT=−i. Then we have

T−^1 Ψ(x)T
=
∑
s=±
∫
dp ̃
[(
T−^1 bs(p)T
)
u∗s(p)e−ipx+
(
T−^1 d†s(p)T
)
v∗s(p)eipx
]
=
∑
s=±
∫
dp ̃
[
ζs∗b−s(−p)u∗s(p)e−ipx+ζsd†−s(−p)vs∗(p)eipx
]
=
∑
s=±
∫
dp ̃
[
ζ−∗sbs(p)u∗−s(−p)eipTx+ζ−sd†s(p)v−∗s(−p)e−ipTx
]
.
(40.27)
In the last line, we have changed the integration variable frompto−p, and
the summation variable fromsto−s. We now use a result from section
38, namely that

u∗−s(−p) =−sCγ 5 us(p),
v−∗s(−p) =−sCγ 5 vs(p). (40.28)
Then, if we chooseζs=s, eq. (40.27) becomes

T−^1 Ψ(x)T=Cγ 5 Ψ(Tx). (40.29)
Thus we see thatD(T) = Cγ 5. (We could also have chosen ζs =−s,
resulting inD(T) =−Cγ 5 ; either choice is acceptable.)
As with parity, we can consider the effect of time reversal on the Weyl
fields. Using eqs. (40.18), (40.29),

C=
(
−εab 0
0 −εa ̇ ̇b
)
, (40.30)
and

γ 5 =
(
−δac 0
0 +δa ̇c ̇
)
, (40.31)
we see that

T−^1 χa(x)T = +χa(Tx),
T−^1 ξ†a ̇(x)T =−ξa† ̇(Tx). (40.32)
Thus left-handed Weyl fields transform into left-handed Weyl fields (and
right-handed into right-handed) under time reversal.

40: Parity, Time Reversal, and Charge Conjugation 259

If we take the hermitian conjugate of eq. (40.32), then raisethe index on
one side while lowering it on the other (and remember that this introduces
a relative minus sign!), we get

T−^1 χ†a ̇(x)T =−χ†a ̇(Tx),
T−^1 ξa(x)T = +ξa(Tx). (40.33)
Comparing eqs. (40.32) and (40.33), we see that they are compatible with
the Majorana conditionχa(x) =ξa(x).
It is interesting and important to evaluate the transformation properties
of fermion bilinears of the formΨAΨ, whereAis some combination of
gamma matrices. We will considerA’s that satisfyA=A, whereA≡
βA†β; in this case,ΨAΨ is hermitian.
Let us begin with parity transformations. FromΨ = Ψ†βand eq. (40.15)
we get
P−^1 Ψ(x)P=−iΨ(Px)β , (40.34)

Combining eqs. (40.15) and (40.34) we find

P−^1
(
ΨAΨ
)
P=Ψ
(
βAβ
)
Ψ, (40.35)
where we have suppressed the spacetime arguments (which transform in
the obvious way). For various particular choices ofAwe have

β 1 β= +1,
βiγ 5 β=−iγ 5 ,
βγ^0 β= +γ^0 ,
βγiβ=−γi,
βγ^0 γ 5 β=−γ^0 γ 5 ,
βγiγ 5 β= +γiγ 5. (40.36)
Therefore, the corresponding hermitian bilinears transform as

P−^1
(
ΨΨ
)
P= +ΨΨ,
P−^1
(
Ψiγ 5 Ψ
)
P=−Ψiγ 5 Ψ,
P−^1
(
ΨγμΨ
)
P= +PμνΨγνΨ,
P−^1
(
Ψγμγ 5 Ψ
)
P=−PμνΨγνγ 5 Ψ, (40.37)
Thus we see thatΨΨ andΨγμΨ are even under a parity transformation,
whileΨiγ 5 Ψ andΨγμγ 5 Ψ are odd. We say thatΨΨ is a scalar,ΨγμΨ

40: Parity, Time Reversal, and Charge Conjugation 260

is a vector orpolar vector,Ψiγ 5 Ψ is a pseudoscalar, and Ψγμγ 5 Ψ is a
pseudovectororaxial vector.
Turning to time reversal, from eq. (40.29) we get

T−^1 Ψ(x)T=Ψ(Tx)γ 5 C−^1. (40.38)
Combining eqs. (40.29) and (40.38), along withT−^1 AT=A∗, we find

T−^1
(
ΨAΨ
)
T=Ψ
(
γ 5 C−^1 A∗Cγ 5
)
Ψ, (40.39)
where we have suppressed the spacetime arguments (which transform in the
obvious way). Recall thatC−^1 γμC=−(γμ)Tand thatC−^1 γ 5 C=γ 5. Also,
γ^0 andγ 5 are real, hermitian, and square to one, whileγiis antihermitian.
Finally,γ 5 anticommutes withγμ. Using all of this info, we find

γ 5 C−^11 ∗Cγ 5 = +1,
γ 5 C−^1 (iγ 5 )∗Cγ 5 =−iγ 5 ,
γ 5 C−^1 (γ^0 )∗Cγ 5 = +γ^0 ,
γ 5 C−^1 (γi)∗Cγ 5 =−γi,
γ 5 C−^1 (γ^0 γ 5 )∗Cγ 5 = +γ^0 γ 5 ,
γ 5 C−^1 (γiγ 5 )∗Cγ 5 =−γiγ 5. (40.40)
Therefore,

T−^1
(
ΨΨ
)
T = +ΨΨ,
T−^1
(
Ψiγ 5 Ψ
)
T =−Ψiγ 5 Ψ,
T−^1
(
ΨγμΨ
)
T =−TμνΨγνΨ,
T−^1
(
Ψγμγ 5 Ψ
)
T =−TμνΨγνγ 5 Ψ. (40.41)
Thus we see thatΨΨ is even under time reversal, whileΨiγ 5 Ψ,ΨγμΨ, and
Ψγμγ 5 Ψ are odd.
For completeness we will also consider the transformation properties of
bilinears under charge conjugation. Recall that

C−^1 Ψ(x)C=CΨT(x),
C−^1 Ψ(x)C= ΨT(x)C. (40.42)
The bilinearΨAΨ therefore transforms as

C−^1
(
ΨAΨ
)
C= ΨTCACΨT. (40.43)
40: Parity, Time Reversal, and Charge Conjugation 261

Since all indices are contracted, we can rewrite the right-hand side as its
transpose, with an extra minus sign for exchanging the orderof the two
fermion fields. We get

C−^1
(
ΨAΨ
)
C=−ΨCTATCTΨ. (40.44)
Recalling thatCT=C−^1 =−C, we have

C−^1
(
ΨAΨ
)
C=Ψ
(
C−^1 ATC
)
Ψ. (40.45)
Once again we can go through the list:

C−^11 TC= +1,
C−^1 (iγ 5 )TC= +iγ 5 ,
C−^1 (γμ)TC=−γμ,
C−^1 (γμγ 5 )TC= +γμγ 5. (40.46)
Therefore,

C−^1
(
ΨΨ
)
C= +ΨΨ,
C−^1
(
Ψiγ 5 Ψ
)
C= +Ψiγ 5 Ψ,
C−^1
(
ΨγμΨ
)
C=−ΨγμΨ,
C−^1
(
Ψγμγ 5 Ψ
)
C= +Ψγμγ 5 Ψ. (40.47)
Thus we see thatΨΨ,Ψiγ 5 Ψ, andΨγμγ 5 Ψ are even under charge conju-
gation, whileΨγμΨ is odd.
For a Majorana field, we haveC−^1 ΨC = Ψ andC−^1 ΨC =Ψ; this
impliesC−^1 (ΨAΨ)C=ΨAΨ for any combination of gamma matricesA.
Since eq. (40.47) tells thatC−^1 (ΨγμΨ)C=−ΨγμΨ for either a Dirac or
Majorana field, it must be thatΨγμΨ = 0 for a Majorana field.
Let us consider the combined effects of the three transformations (C,
P, andT) on the bilinears. From eqs. (40.37), (40.41), and (40.47),we have

(CPT)−^1
(
ΨΨ
)
CPT= +ΨΨ,
(CPT)−^1
(
Ψiγ 5 Ψ
)
CPT= +Ψiγ 5 Ψ,
(CPT)−^1
(
ΨγμΨ
)
CPT=−ΨγμΨ,
(CPT)−^1
(
Ψγμγ 5 Ψ
)
CPT=−Ψγμγ 5 Ψ, (40.48)
where we have usedPμνTνρ=−δμρ. We see thatΨΨ andΨiγ 5 Ψ are both
even underCPT, whileΨγμΨ andΨγμγ 5 Ψ are both odd. These are (it

40: Parity, Time Reversal, and Charge Conjugation 262

turns out) examples of a more general rule: a fermion bilinear withnvector
indices (and no uncontracted spinor indices) is even (odd) underCPTifn
is even (odd). This also applies if we allow derivatives acting on the fields,
since each component of∂μis odd under the combinationPT and even
underC.
For scalar and vector fields, it is always possible to choose the phase
factors in theC,P, andTtransformations so that, overall, they obey the
same rule: a hermitian combination of fields and derivativesis even or odd
depending on the total number of uncontracted vector indices. Putting this
together with our result for fermion bilinears, we see that any hermitian
combination of any set of fields (scalar, vector, Dirac, Majorana) and their
derivatives that is a Lorentz scalar (and so carries no indices) is even under
CPT. Since the lagrangian must be formed out of such combinations, we
haveL(x)→L(−x) underCPT, and so the actionS=

∫
d^4 xLis invariant.
This is theCPTtheorem.

Reference Notes
A detailed treatment ofCPTfor fields of any spin is given inWeinberg I.

Problems
40.1) Find the transformation properties ofΨSμνΨ andΨiSμνγ 5 Ψ under
P,T, andC. Verify that they are both even underCPT, as claimed.
Do either or both vanish if Ψ is a Majorana field?

41: LSZ Reduction for Spin-One-Half Particles 263

41 LSZ Reduction for Spin-One-Half Particles (5, 39)
Particles
Prerequisite: 5, 39
Let us now consider how to construct appropriate initial andfinal states
for scattering experiments. We will first consider the case of a Dirac field
Ψ, and assume that its interactions respect the U(1) symmetry that gives
rise to the conserved currentjμ=ΨγμΨ and its associated chargeQ.
In the free theory, we can create a state of one particle by acting on the
vacuum state with a creation operator:

|p,s,+〉=b†s(p)| 0 〉, (41.1)
|p,s,−〉=d†s(p)| 0 〉, (41.2)
where the label±on the ket indicates the value of the U(1) chargeQ, and

b†s(p) =
∫
d^3 x eipxΨ(x)γ^0 us(p), (41.3)
d†s(p) =
∫
d^3 x eipxvs(p)γ^0 Ψ(x). (41.4)
Recall thatb†s(p) andd†s(p) are time independent in the free theory. The
states|p,s,±〉have the Lorentz-invariant normalization

〈p,s,q|p′,s′,q′〉= (2π)^32 ω δ^3 (p−p′)δss′δqq′, (41.5)
whereω= (p^2 +m^2 )^1 /^2.
Let us consider an operator that (in the free theory) createsa particle
with definite spin and charge, localized in momentum space nearp 1 , and
localized in position space near the origin:

b† 1 ≡
∫
d^3 p f 1 (p)b†s 1 (p), (41.6)
where
f 1 (p)∝exp[−(p−p 1 )^2 / 4 σ^2 ] (41.7)

is an appropriate wave packet, andσis its width in momentum space. If
we time evolve (in the Schr ̈odinger picture) the state created by this time-
independent operator, then the wave packet will propagate (and spread
out). The particle will thus be localized far from the originast→±∞. If
we consider instead an initial state of the form|i〉=b† 1 b† 2 | 0 〉, wherep 16 =p 2 ,
then we have two particles that are widely separated in the far past.
Let us guess that this still works in the interacting theory.One compli-
cation is thatb†s(p) will no longer be time independent, and sob† 1 , eq. (41.6),

41: LSZ Reduction for Spin-One-Half Particles 264

becomes time dependent as well. Our guess for a suitable initial state for
a scattering experiment is then

|i〉= lim
t→−∞
b† 1 (t)b† 2 (t)| 0 〉. (41.8)
By appropriately normalizing the wave packets, we can make〈i|i〉= 1, and
we will assume that this is the case. Similarly, we can consider a final state

|f〉= lim
t→+∞
b† 1 ′(t)b† 2 ′(t)| 0 〉, (41.9)
wherep′ 16 =p′ 2 , and〈f|f〉= 1. This describes two widely separated par-
ticles in the far future. (We could also consider acting withmore creation
operators, if we are interested in the production of some extra particles in
the collision of two, or usingd†operators instead ofb†operators for some
or all of the initial and final particles.) Now the scatteringamplitude is
simply given by〈f|i〉.
We need to find a more useful expression for〈f|i〉. To this end, let us
note that

b† 1 (−∞)−b† 1 (+∞)
=−
∫+∞
−∞
dt ∂ 0 b† 1 (t)
=−
∫
d^3 p f 1 (p)
∫
d^4 x ∂ 0
(
eipxΨ(x)γ^0 us 1 (p)
)
.
=−
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)
(
γ^0
←
∂ 0 −iγ^0 p^0
)
us 1 (p)eipx
=−
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)
(
γ^0
←
∂ 0 −iγipi−im
)
us 1 (p)eipx
=−
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)
(
γ^0
←
∂ 0 −γi
→
∂i−im
)
us 1 (p)eipx
=−
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)
(
γ^0
←
∂ 0 +γi
←
∂i−im
)
us 1 (p)eipx
=i
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)(+i
←
/∂+m)us 1 (p)eipx. (41.10)
The first equality is just the fundamental theorem of calculus. To get the
second, we substituted the definition ofb† 1 (t), and combined thed^3 xfrom
this definition with thedtto getd^4 x. The third comes from straightforward
evaluation of the time derivatives. The fourth uses (/p+m)us(p) = 0. The
fifth writesipias∂iacting oneipx. The sixth uses integration by parts to
move the∂ionto the fieldΨ(x); here the wave packet is needed to avoid a
surface term. The seventh simply identifiesγ^0 ∂ 0 +γi∂ias /∂.
In free-field theory, the right-hand side of eq. (41.10) is zero, since Ψ(x)
obeys the Dirac equation, which, after barring it, reads

Ψ(x)(+i
←
∂/+m) = 0. (41.11)
41: LSZ Reduction for Spin-One-Half Particles 265

In an interacting theory, however, the right-hand side of eq. (41.10) will not
be zero.
We will also need the hermitian conjugate of eq. (41.10), which (after
some slight rearranging) reads

b 1 (+∞)−b 1 (−∞)
=i
∫
d^3 p f 1 (p)
∫
d^4 x e−ipxus 1 (p)(−i/∂+m)Ψ(x), (41.12)
and the analogous formulae for thedoperators,

d† 1 (−∞)−d† 1 (+∞)
=−i
∫
d^3 p f 1 (p)
∫
d^4 x eipxvs 1 (p)(−i∂/+m)Ψ(x), (41.13)
d 1 (+∞)−d 1 (−∞)
=−i
∫
d^3 p f 1 (p)
∫
d^4 xΨ(x)(+i
←
∂/+m)vs 1 (p)e−ipx. (41.14)
Let us now return to the scattering amplitude we were considering,
〈f|i〉=〈 0 |b 2 ′(+∞)b 1 ′(+∞)b† 1 (−∞)b† 2 (−∞)| 0 〉. (41.15)
Note that the operators are in time order. Thus, if we feel like it, we can
put in atime-ordering symbolwithout changing anything:

〈f|i〉=〈 0 |Tb 2 ′(+∞)b 1 ′(+∞)b† 1 (−∞)b† 2 (−∞)| 0 〉. (41.16)
The symbol T means the product of operators to its right is to be ordered,
not as written, but with operators at later times to the left of those at
earlier times. However,there is an extra minus sign if this rearrangement
involves an odd number of exchanges of these anticommuting operators.
Now let us use eqs. (41.10) and (41.12) in eq. (41.16). The time-ordering
symbol automatically moves allbi′(−∞)’s to the right, where they anni-
hilate| 0 〉. Similarly, allb†i(+∞)’s move to the left, where they annihilate
〈 0 |.
The wave packets no longer play a key role, and we can take theσ→ 0
limit in eq. (41.7), so thatf 1 (p) =δ^3 (p−p 1 ). The initial and final states
now have a delta-function normalization, the multiparticle generalization of
eq. (41.5). We are left with theLehmann-Symanzik-Zimmermann reduction
formulafor spin-one-half particles,

〈f|i〉=i^4
∫
d^4 x 1 d^4 x 2 d^4 x 1 ′d^4 x 2 ′
×e−ip
′ 1 x′ 1
[us 1 ′(p 1 ′)(−i/∂ 1 ′+m)]α 1 ′
41: LSZ Reduction for Spin-One-Half Particles 266

×e−ip
′ 2 x′ 2
[us 2 ′(p 2 ′)(−i/∂ 2 ′+m)]α 2 ′
×〈 0 |T Ψα 2 ′(x 2 ′)Ψα 1 ′(x 1 ′)Ψα 1 (x 1 )Ψα 2 (x 2 )| 0 〉
×[(+i
←
/∂ 1 +m)us 1 (p 1 )]α 1 eip^1 x^1
×[(+i
←
/∂ 2 +m)us 2 (p 2 )]α 2 eip^2 x^2. (41.17)
The generalization of the LSZ formula to other processes should be clear;
insert a time-ordering symbol, and make the following replacements:

b†s(p)in→+i
∫
d^4 xΨ(x)(+i
←
/∂+m)us(p)e+ipx, (41.18)
bs(p)out→+i
∫
d^4 x e−ipxus(p)(−i/∂+m)Ψ(x), (41.19)
d†s(p)in→ −i
∫
d^4 x e+ipxvs(p)(−i∂/+m)Ψ(x), (41.20)
ds(p)out→ −i
∫
d^4 xΨ(x)(+i
←
/∂+m)vs(p)e−ipx, (41.21)
where we have used the subscripts “in” and “out” to denotet→−∞and
t→+∞, respectively.
All of this holds for a Majorana field as well. In that case,ds(p) =bs(p),
and we can useeithereq. (41.18)oreq. (41.20) for the incoming particles,
andeithereq. (41.19)oreq. (41.21) for the outgoing particles, whichever is
more convenient. The Majorana conditionΨ = ΨTCguarantees that the
results will be equivalent.
As in the case of a scalar field, we cheated a little in our derivation
of the LSZ formula, because we assumed that the creation operators of
freefield theory would work comparably in theinteractingtheory. After
performing an analysis that is entirely analogous to what wedid for the
scalar in section 5, we come to the same conclusion: the LSZ formula holds
provided the field is properly normalized. For a Dirac field, we must require

〈 0 |Ψ(x)| 0 〉= 0, (41.22)
〈p,s,+|Ψ(x)| 0 〉= 0, (41.23)
〈p,s,−|Ψ(x)| 0 〉=vs(p)e−ipx, (41.24)
〈p,s,+|Ψ(x)| 0 〉=us(p)e−ipx, (41.25)
〈p,s,−|Ψ(x)| 0 〉= 0, (41.26)
where〈 0 | 0 〉= 1, and the one-particle states are normalized according to
eq. (41.5).

41: LSZ Reduction for Spin-One-Half Particles 267

The zeros on the right-hand sides of eqs. (41.23) and (41.26)are required
by charge conservation. To see this, start with [Ψ(x),Q] = +Ψ(x), take the
matrix elements indicated, and useQ| 0 〉= 0 andQ|p,s,±〉=±|p,s,±〉.
The zero on the right-hand side of eq. (41.22) is required by Lorentz
invariance. To see this, start with [Ψ(0),Mμν] =SμνΨ(0), and take the
expectation value in the vacuum state| 0 〉. If| 0 〉is Lorentz invariant (as we
will assume), then it is annihilated by the Lorentz generatorsMμν, which
means that we must haveSμν〈 0 |Ψ(0)| 0 〉= 0; this is possible for allμand
νonly if〈 0 |Ψ(0)| 0 〉= 0, which (by translation invariance) is possible only
if〈 0 |Ψ(x)| 0 〉= 0.
The right-hand sides of eqs. (41.24) and (41.25) are similarly fixed by
Lorentz invariance: only the overall scale might be different in an interact-
ing theory. However, the LSZ formula is correctly normalized if and only if
eqs. (41.24) and (41.25) hold as written. We will enforce this by rescaling
(or, one might say,renormalizing) Ψ(x) by an overall constant. This is
just a change of the name of the operator of interest, and doesnot affect
the physics. However, the rescaled Ψ(x) will obey eqs. (41.24) and (41.25).
(These two equations are related by charge conjugation, andso actually
constitute only one condition on Ψ.)
For a Majorana field, there is no conserved charge, and we have
〈 0 |Ψ(x)| 0 〉= 0, (41.27)
〈p,s|Ψ(x)| 0 〉=vs(p)e−ipx, (41.28)
〈p,s|Ψ(x)| 0 〉=us(p)e−ipx, (41.29)

instead of eqs. (41.22–41.26).
The renormalization of Ψ necessitates including appropriateZfactors
in the lagrangian. Consider, for example,

L=iZΨ/∂Ψ−ZmmΨΨ−^14 Zgg(ΨΨ)^2 , (41.30)
where Ψ is a Dirac field, andgis a coupling constant. We choose the three
constantsZ,Zm, andZgso that the following three conditions are satisfied:
mis the mass of a single particle;gis fixed by some appropriate scattering
cross section; and eq. (41.24) and is obeyed. [Eq. (41.25) then follows by
charge conjugation.]
Next, we must develop the tools needed to compute the correlation
functions〈 0 |TΨα 1 ′(x 1 ′)...Ψα 1 (x 1 )...| 0 〉 in an interacting quantum field
theory.

Problems
41.1) Assuming that eq. (39.40) holds for the exact single-particle states,
verify eqs. (41.23) and (41.26), up to overall scale.

42: The Free Fermion Propagator 268

42 The Free Fermion Propagator (39)
Prerequisite: 39
Consider a free Dirac field

Ψ(x) =
∑
s=±
∫
dp ̃
[
bs(p)us(p)eipx+d†s(p)vs(p)e−ipx
]
, (42.1)
Ψ(y) =
∑
s′=±
∫
̃dp′
[
b†s′(p′)us′(p′)e−ip
′y
+ds′(p′)vs′(p′)eip
′y]
, (42.2)
where
bs(p)| 0 〉=ds(p)| 0 〉= 0, (42.3)

and

{bs(p),b†s′(p′)}= (2π)^3 δ^3 (p−p′) 2ωδss′, (42.4)
{ds(p),d†s′(p′)}= (2π)^3 δ^3 (p−p′) 2ωδss′, (42.5)
and all the other possible anticommutators betweenbanddoperators (and
their hermitian conjugates) vanish.
We wish to compute the Feynman propagator

S(x−y)αβ≡i〈 0 |TΨα(x)Ψβ(y)| 0 〉, (42.6)
where T denotes the time-ordered product,

TΨα(x)Ψβ(y)≡θ(x^0 −y^0 )Ψα(x)Ψβ(y)−θ(y^0 −x^0 )Ψβ(y)Ψα(x), (42.7)
andθ(t) is the unit step function. Note the minus sign in the second term;
this is needed because Ψα(x)Ψβ(y) =−Ψβ(y)Ψα(x) whenx^06 =y^0.
We can now compute〈 0 |Ψα(x)Ψβ(y)| 0 〉and〈 0 |Ψβ(y)Ψα(x)| 0 〉by in-
serting eqs. (42.1) and (42.2), and then using eqs. (42.3–42.5). We get

〈 0 |Ψα(x)Ψβ(y)| 0 〉
=
∑
s,s′
∫
̃dp ̃dp′eipxe−ip′yus(p)αus′(p′)β〈 0 |bs(p)b†s′(p′)| 0 〉
=
∑
s,s′
∫
̃dp ̃dp′eipxe−ip′yus(p)αus′(p′)β(2π)^3 δ^3 (p−p′) 2ωδss′
=
∑
s
∫
̃dp eip(x−y)us(p)αus(p)β
=
∫
dp e ̃ ip(x−y)(−p/+m)αβ. (42.8)
42: The Free Fermion Propagator 269

To get the last line, we used a result from section 38. Similarly,

〈 0 |Ψβ(y)Ψα(x)| 0 〉
=
∑
s,s′
∫
dp ̃dp ̃′e−ipxeip′yvs(p)αvs′(p′)β〈 0 |ds′(p′)d†s(p)| 0 〉
=
∑
s,s′
∫
dp ̃dp ̃′e−ipxeip′yvs(p)αvs′(p′)β(2π)^3 δ^3 (p−p′) 2ωδss′
=
∑
s
∫
dp e ̃ −ip(x−y)vs(p)αvs(p)β
=
∫
dp e ̃ −ip(x−y)(−p/−m)αβ. (42.9)
We can combine eqs. (42.8) and (42.9) into a compact formula for the time-
ordered product by means of the identity

∫ d (^4) p
(2π)^4
eip(x−y)f(p)
p^2 +m^2 −iǫ
=iθ(x^0 −y^0 )
∫
dpe ̃ ip(x−y)f(p)
+iθ(y^0 −x^0 )
∫
dpe ̃ −ip(x−y)f(−p), (42.10)
wheref(p) is a polynomial inp; the derivation of eq. (42.10) was sketched
in section 8. We get
〈 0 |TΨα(x)Ψβ(y)| 0 〉=

1
i
∫
d^4 p
(2π)^4
eip(x−y)
(−p/+m)αβ
p^2 +m^2 −iǫ
, (42.11)
and so

S(x−y)αβ=
∫ d (^4) p
(2π)^4
eip(x−y)
(−p/+m)αβ
p^2 +m^2 −iǫ

. (42.12)
Note thatS(x−y) is a Green’s function for the Dirac wave operator:

(−i∂/x+m)αβS(x−y)βγ=
∫
d^4 p
(2π)^4
eip(x−y)
(/p+m)αβ(−p/+m)βγ
p^2 +m^2 −iǫ
=
∫
d^4 p
(2π)^4
eip(x−y)
(p^2 +m^2 )δαγ
p^2 +m^2 −iǫ
=δ^4 (x−y)δαγ. (42.13)
Similarly,

S(x−y)αβ(+i
←
/∂y+m)βγ=
∫ d (^4) p
(2π)^4
eip(x−y)
(−p/+m)αβ(/p+m)βγ
p^2 +m^2 −iǫ
=
∫ d (^4) p
(2π)^4
eip(x−y)
(p^2 +m^2 )δαγ
p^2 +m^2 −iǫ
=δ^4 (x−y)δαγ. (42.14)

42: The Free Fermion Propagator 270

We can also consider〈 0 |TΨα(x)Ψβ(y)| 0 〉and〈 0 |TΨα(x)Ψβ(y)| 0 〉, but it is
easy to see that now there is no way to pair up abwith ab†or adwith a
d†, and so

〈 0 |TΨα(x)Ψβ(y)| 0 〉= 0, (42.15)
〈 0 |TΨα(x)Ψβ(y)| 0 〉= 0. (42.16)
Next, consider a Majorana field
Ψ(x) =
∑
s=±
∫
dp ̃
[
bs(p)us(p)eipx+b†s(p)vs(p)e−ipx
]
, (42.17)
Ψ(y) =
∑
s′=±
∫
̃dp′
[
b†s′(p′)us′(p′)e−ip
′y
+bs′(p′)vs′(p′)eip
′y]
. (42.18)

It is easy to see that〈 0 |TΨα(x)Ψβ(y)| 0 〉is the same as it is in the Dirac
case; the only difference in the calculation is that we would havebandb†in
place ofdandd†in the second line of eq. (42.9), and this does not change
the final result. Thus,

i〈 0 |TΨα(x)Ψβ(y)| 0 〉=S(x−y)αβ, (42.19)
whereS(x−y) is given by eq. (42.12).
However, eqs. (42.15) and (42.16) no longer hold for a Majorana field.
Instead, the Majorana condition Ψ = ΨTC, which can be rewritten as
ΨT=ΨC−^1 , implies

i〈 0 |TΨα(x)Ψβ(y)| 0 〉=i〈 0 |TΨα(x)Ψγ(y)| 0 〉(C−^1 )γβ
= [S(x−y)C−^1 ]αβ. (42.20)
Similarly, usingCT=C−^1 , we can write the Majorana condition asΨT=
C−^1 Ψ, and so

i〈 0 |TΨα(x)Ψβ(y)| 0 〉=i(C−^1 )αγ〈 0 |TΨγ(x)Ψβ(y)| 0 〉
= [C−^1 S(x−y)]αβ. (42.21)
Of course,C−^1 =−C, but it will prove more convenient to leave eqs. (42.20)
and (42.21) as they are.
We can also consider the vacuum expectation value of a time-ordered
product of more than two fields. In the Dirac case, we must havean equal
number of Ψ’s andΨ’s to get a nonzero result; and then, the Ψ’s andΨ’s
must pair up to form propagators. There is an extra minus signif the

42: The Free Fermion Propagator 271

ordering of the fields in their pairs is an odd permutation of the original
ordering. For example,

i^2 〈 0 |TΨα(x)Ψβ(y)Ψγ(z)Ψδ(w)| 0 〉= +S(x−y)αβS(z−w)γδ
−S(x−w)αδS(z−y)γβ.(42.22)
In the Majorana case, we may as well let all the fields be Ψ’s (since we can
always replace aΨ with ΨTC). Then we must pair them up in all possible
ways. There is an extra minus sign if the ordering of the fieldsin their pairs
is an odd permutation of the original ordering. For example,

i^2 〈 0 |TΨα(x)Ψβ(y)Ψγ(z)Ψδ(w)| 0 〉= + [S(x−y)C−^1 ]αβ[S(z−w)C−^1 ]γδ
−[S(x−z)C−^1 ]αγ[S(y−w)C−^1 ]βδ
+ [S(x−w)C−^1 ]αδ[S(y−z)C−^1 ]βγ.
(42.23)
Note that the ordering within a pair does not matter, since

[S(x−y)C−^1 ]αβ=−[S(y−x)C−^1 ]βα. (42.24)
This follows from anticommutation of the fields and eq. (42.20).

Problems
42.1) Prove eq. (42.24) directly, using properties of theCmatrix.

43: The Path Integral for Fermion Fields 272

43 The Path Integral for Fermion Fields (9, 42)
Prerequisite: 9, 42
We would like to write down a path integral formula for the vacuum-
expectation value of a time-ordered product of free Dirac orMajorana fields.
Recall that for a real scalar field with

L 0 =−^12 ∂μφ∂μφ−^12 m^2 φ^2
=−^12 φ(−∂^2 +m^2 )φ−^12 ∂μ(φ∂μφ), (43.1)
we have

〈 0 |Tφ(x 1 )...| 0 〉=
1
i
δ
δJ(x 1 )
...Z 0 (J)
∣∣
∣J=0, (43.2)
where

Z 0 (J) =
∫
Dφexp
[
i
∫
d^4 x(L 0 +Jφ)
]
. (43.3)

In this formula, we use the epsilon trick (see section 6) of replacingm^2 with
m^2 −iǫto construct the vacuum as the initial and final state. Then weget

Z 0 (J) = exp
[
i
2
∫
d^4 xd^4 y J(x)∆(x−y)J(y)
]
, (43.4)
where the Feynman propagator

∆(x−y) =
∫
d^4 k
(2π)^4
eik(x−y)
k^2 +m^2 −iǫ
(43.5)
is the inverse of the Klein-Gordon wave operator:

(−∂x^2 +m^2 )∆(x−y) =δ^4 (x−y). (43.6)
For a complex scalar field with
L 0 =−∂μφ†∂μφ−m^2 φ†φ
=−φ†(−∂^2 +m^2 )φ−∂μ(φ†∂μφ), (43.7)
we have instead

〈 0 |Tφ(x 1 )...φ†(y 1 )...| 0 〉=
1
i
δ
δJ†(x 1 )
...
1
i
δ
δJ(y 1 )
...Z 0 (J†,J)
∣∣
∣J=J†=0,
(43.8)
where

Z 0 (J†,J) =
∫
Dφ†Dφexp
[
i
∫
d^4 x(L 0 +J†φ+φ†J)
]
= exp
[
i
∫
d^4 xd^4 y J†(x)∆(x−y)J(y)
]
. (43.9)

43: The Path Integral for Fermion Fields 273

We treatJandJ†as independent variables when evaluating eq. (43.8).
In the case of a fermion field, we should have something similar, except
that we need to account for the extra minus signs from anticommutation.
For this to work out, a functional derivative with respect toan anticom-
muting variable must itself be treated as anticommuting. Thus if we define
an anticommuting sourceη(x) for a Dirac field, we can write

δ
δη(x)
∫
d^4 y
[
η(y)Ψ(y) +Ψ(y)η(y)
]
=−Ψ(x), (43.10)
δ
δη(x)
∫
d^4 y
[
η(y)Ψ(y) +Ψ(y)η(y)
]
= +Ψ(x). (43.11)
The minus sign in eq. (43.10) arises because theδ/δηmust pass throughΨ
before reachingη.
Thus, consider a free Dirac field with

L 0 =iΨ/∂Ψ−mΨΨ
=−Ψ(−i∂/+m)Ψ. (43.12)
A natural guess for the appropriate path-integral formula,based on analogy
with eq. (43.9), is

〈 0 |TΨα 1 (x 1 )...Ψβ 1 (y 1 )...| 0 〉
=
1
i
δ
δηα 1 (x 1 )
... i
δ
δηβ 1 (y 1 )
... Z 0 (η,η)
∣∣
∣
η=η=0
, (43.13)
where

Z 0 (η,η) =
∫
DΨDΨ exp
[
i
∫
d^4 x(L 0 +ηΨ +Ψη)
]
= exp
[
i
∫
d^4 xd^4 yη(x)S(x−y)η(y)
]
, (43.14)
and the Feynman propagator

S(x−y) =
∫
d^4 p
(2π)^4
(−p/+m)eip(x−y)
p^2 +m^2 −iǫ
(43.15)
is the inverse of the Dirac wave operator:

(−i∂/x+m)S(x−y) =δ^4 (x−y). (43.16)
Note that eachδ/δηin eq. (43.13) comes with a factor ofirather than the
usual 1/i; this reflects the extra minus sign of eq. (43.10). We treatηandη

43: The Path Integral for Fermion Fields 274

as independent variables when evaluating eq. (43.13). It isstraightforward
to check (by working out a few examples) that eqs. (43.13–43.16) do indeed
reproduce the result of section 42 for the vacuum expectation value of a
time-ordered product of Dirac fields.
This is really all we need to know. Recall that, for a complex scalar
field with interactions specified byL 1 (φ†,φ), we have

Z(J†,J) ∝exp
[
i
∫
d^4 xL 1
(
1
i
δ
δJ(x)
,
1
i
δ
δJ†(x)
)]
Z 0 (J†,J), (43.17)
where the overall normalization is fixed byZ(0,0) = 1. Thus, for a Dirac
field with interactions specified byL 1 (Ψ,Ψ), we have

Z(η,η) ∝ exp
[
i
∫
d^4 xL 1
(
i
δ
δη(x)
,
1
i
δ
δη(x)
)]
Z 0 (η,η), (43.18)
where again the overall normalization is fixed byZ(0,0) = 1. Vacuum
expectation values of time-ordered products of Dirac fieldsin an interact-
ing theory will now be given by eq. (43.13), but withZ 0 (η,η) replaced by
Z(η,η). Then, just as for a scalar field, this will lead to a Feynman-diagram
expansion forZ(η,η). There are two extra complications: we must keep
track of the spinor indices, and we must keep track of the extra minus signs
from anticommutation. Both tasks are straightforward; we will take them
up in section 45.
Next, let us consider a Majorana field with

L 0 = 2 iΨTC∂/Ψ−^12 mΨTCΨ
=−^12 ΨTC(−i∂/+m)Ψ. (43.19)
A natural guess for the appropriate path-integral formula,based on analogy
with eq. (43.2), is

〈 0 |TΨα 1 (x 1 )...| 0 〉=
1
i
δ
δηα 1 (x 1 )
... Z 0 (η)
∣∣
∣
η=0
, (43.20)
where

Z 0 (η) =
∫
DΨ exp
[
i
∫
d^4 x(L 0 +ηTΨ)
]
= exp
[
−
i
2
∫
d^4 xd^4 y ηT(x)S(x−y)C−^1 η(y)
]
. (43.21)

The Feynman propagatorS(x−y)C−^1 is the inverse of the Majorana wave
operatorC(−i/∂+m):

C(−i/∂x+m)S(x−y)C−^1 =δ^4 (x−y). (43.22)
43: The Path Integral for Fermion Fields 275

The extra minus sign in eq. (43.21), as compared with eq. (43.14), arises
because all functional derivatives in eq. (43.20) are accompanied by 1/i,
rather than half by 1/iand half byi, as in eq. (43.13). It is now straight-
forward to check (by working out a few examples) that eqs. (43.20–43.22)
do indeed reproduce the result of section 42 for the vacuum expectation
value of a time-ordered product of Majorana fields.

44: Formal Development of Fermionic Path Integrals 276

44 Formal Development of Fermionic Path Integrals (43)
Integrals
Prerequisite: 43
In 43, we formally defined the fermionic path integral for a free Dirac field
Ψ via

Z 0 (η,η) =
∫
DΨDΨ exp
[
i
∫
d^4 xΨ(i/∂−m)Ψ +ηΨ +Ψη
]
= exp
[
i
∫
d^4 xd^4 yη(x)S(x−y)η(y)
]
, (44.1)
where the Feynman propagatorS(x−y) is the inverse of the Dirac wave
operator:
(−i∂/x+m)S(x−y) =δ^4 (x−y). (44.2)

We would like to find a mathematical framework that allows us to derive
this formula, rather than postulating it by analogy.
Consider a set ofanticommuting numbersorGrassmann variablesψi
that obey
{ψi,ψj}= 0, (44.3)

wherei= 1,...,n. Let us begin with the very simplest case ofn= 1, and
thus a single anticommuting numberψthat obeysψ^2 = 0. We can define
a functionf(ψ) of such an object via a Taylor expansion; becauseψ^2 = 0,
this expansion ends with the second term:

f(ψ) =a+ψb. (44.4)
The reason for writing the coefficientbto the right of the variableψwill
become clear in a moment.
Next we would like to define the derivative off(ψ) with respect toψ.
Before we can do so, we must decide iff(ψ) itself is to be commuting
or anticommuting; generally we will be interested in functions that are
themselves commuting. In this case,ain eq. (44.4) should be treated as an
ordinary commuting number, butbshould be treated as an anticommuting
number:{b,b}={b,ψ}= 0. In this case,f(ψ) =a+ψb=a−bψ.
Now we can define two kinds of derivatives. Theleft derivativeoff(ψ)
with respect toψis given by the coefficient ofψwhenf(ψ) is written with
theψalways on the far left:

∂ψf(ψ) = +b. (44.5)
44: Formal Development of Fermionic Path Integrals 277

Similarly, theright derivativeoff(ψ) with respect to ψis given by the
coefficient ofψwhenf(ψ) is written with theψalways on the far right:

f(ψ)
←
∂ψ=−b. (44.6)
Generally, when we write a derivative with respect to a Grassmann vari-
able, we mean the left derivative. However, in section 37, when we wrote
the canonical momentum for a fermionic fieldψ asπ =∂L/∂(∂ 0 ψ), we
actually meant the right derivative. (This is a standard, though rarely
stated, convention.) Correspondingly, we wrote the hamiltonian density as
H=π∂ 0 ψ−L, with∂ 0 ψto the right ofπ.
Finally, we would like to define a definite integral, analogous to inte-
grating a real variablexfrom minus to plus infinity. The key features of
such an integral overx(when it converges) are linearity,

∫+∞
−∞
dxcf(x) =c
∫+∞
−∞
dxf(x), (44.7)
and invariance under shifts of the dependent variablexby a constant:
∫+∞

−∞
dxf(x+a) =
∫+∞
−∞
dxf(x). (44.8)
Up to an overall numerical factor that is the same for everyf(ψ), the
only possible nontrivial definition of

∫
dψ f(ψ) that is both linear and shift
invariant is ∫
dψ f(ψ) =b. (44.9)

Now let us generalize this ton >1. We have
f(ψ) =a+ψibi+^12 ψi 1 ψi 2 ci 1 i 2 +...+n^1 !ψi 1 ...ψindi 1 ...in, (44.10)
where the indices are implicitly summed. Here we have written the coef-
ficients to the right of the variables to facilitate left-differentiation. These
coefficients are completely antisymmetric on exchange of anytwo indices.
The left derivative off(ψ) with respect toψjis

∂
∂ψjf(ψ) =bj+ψicji+...+
1
(n−1)!ψi^2 ...ψindji^2 ...in. (44.11)
Next we would like to find a linear, shift-invariant definition of the
integral off(ψ). Note that the antisymmetry of the coefficients implies
that
di 1 ...in=dεi 1 ...in. (44.12)

wheredis a just a number (ordinary iffis commuting andnis even, Grass-
mann iff is commuting andnis odd, etc.), andεi 1 ...inis the completely

44: Formal Development of Fermionic Path Integrals 278

antisymmetric Levi-Civita symbol withε 1 ...n = +1. This numberdis a
candidate (in fact, up to an overall numerical factor, the only candidate!)
for the integral off(ψ): ∫

dnψ f(ψ) =d. (44.13)
Although eq. (44.13) really tells us everything we need to know about

∫
dnψ,
we can, if we like, writednψ=dψn...dψ 1 (note the backwards ordering),
and treat the individual differentials as anticommuting: {dψi,dψj} = 0,
{dψi,ψj}= 0. Then we take

∫
dψi= 0 and
∫
dψiψj =δij as our basic
formulae, and use them to derive eq. (44.13).
Let us work out some consequences of eq. (44.13). Consider what hap-
pens if we make a linear change of variable,

ψi=Jijψ′j, (44.14)
whereJjiis a matrix of commuting numbers (and therefore can be written
on either the left or right ofψj′). We now have

f(ψ) =a+...+n^1 !(Ji 1 j 1 ψ′j 1 )...(Jinjnψ′jn)εi 1 ...ind. (44.15)
Next we use
εi 1 ...inJi 1 j 1 ...Jinjn= (detJ)εj 1 ...jn, (44.16)

which holds for anyn×nmatrixJ, to get

f(ψ) =a+...+n^1 !ψ′i 1 ...ψ′inεi 1 ...in(detJ)d. (44.17)
If we now integratef(ψ) overdnψ′, eq. (44.13) tells us that the result is
(detJ)d. Thus,
∫
dnψ f(ψ) = (detJ)−^1

∫
dnψ′f(ψ). (44.18)
Recall that, for integrals over commuting real numbersxiwithxi=Jijx′j,
we have instead
∫
dnxf(x) = (detJ)+1

∫
dnx′f(x). (44.19)
Note the opposite sign on the power of the determinant.
Now consider a quadratic formψTMψ=ψiMijψj, whereMis an anti-
symmetric matrix of commuting numbers (possibly complex).Let’s evalu-
ate the gaussian integral

∫
dnψexp(^12 ψTMψ). For example, forn= 2, we
have

M=
(
0 +m
−m 0
)
, (44.20)
44: Formal Development of Fermionic Path Integrals 279

andψTMψ= 2mψ 1 ψ 2. Thus exp(^12 ψTMψ) = 1 +mψ 1 ψ 2 , and so

∫
dnψexp(^12 ψTMψ) =m. (44.21)
For largern, we use the fact that a complex antisymmetric matrix can be
brought to a block-diagonal form via

UTMU=



0 +m 1
−m 1 0
...


, (44.22)
whereUis a unitary matrix, and eachmIis real and positive. (Ifnis odd
there is a final row and column of all zeroes; from here on, we assumenis
even.) We can now letψi=Uijψj′; then, we have

∫
dnψexp(^12 ψTMψ) = (detU)−^1
n/∏ 2
I=1
∫
d^2 ψIexp(^12 ψTMIψ), (44.23)
whereMIrepresents one of the 2×2 blocks in eq. (44.22). Each of these
two-dimensional integrals can be evaluated using eq. (44.21), and so

∫
dnψexp(^12 ψTMψ) = (detU)−^1
n/∏ 2
I=1
mI. (44.24)
Taking the determinant of eq. (44.22), we get

(detU)^2 (detM) =
n/∏ 2
I=1
m^2 I. (44.25)
We can therefore rewrite the right-hand side of eq. (44.24) as
∫
dnψexp(^12 ψTMψ) = (detM)^1 /^2. (44.26)

In this form, there is a sign ambiguity associated with the square root; it
is resolved by eq. (44.24). However, the overall sign (more generally, any
overall numerical factor) will never be of concern to us, so we can use
eq. (44.26) without worrying about the correct branch of thesquare root.
It is instructive to compare eq. (44.26) with the corresponding gaussian
integral for commuting real numbers,
∫
dnxexp(−^12 xTMx) = (2π)n/^2 (detM)−^1 /^2. (44.27)

44: Formal Development of Fermionic Path Integrals 280

HereMis a complex symmetric matrix. Again, note the opposite signon
the power of the determinant.
Now let us introduce the notion ofcomplex Grassmann variables via

χ≡√^12 (ψ 1 +iψ 2 ),
χ ̄≡√^12 (ψ 1 −iψ 2 ). (44.28)
We can invert this to get
(
ψ 1
ψ 2

)
=√^12
(
1 1
i −i
)(
χ ̄
χ
)
. (44.29)

The determinant of this transformation matrix is−i, and so

d^2 ψ=dψ 2 dψ 1 = (−i)−^1 dχdχ. ̄ (44.30)
Also,ψ 1 ψ 2 =−iχχ ̄. Thus we have
∫
dχdχ ̄χχ ̄ = (−i)(−i)−^1

∫
dψ 2 dψ 1 ψ 1 ψ 2 = 1. (44.31)
Thus, if we have a function

f(χ,χ ̄) =a+χb+ ̄χc+ ̄χχd , (44.32)
its integral is ∫

dχdχf ̄ (χ,χ ̄) =d. (44.33)
In particular, ∫

dχdχ ̄exp(mχχ ̄ ) =m. (44.34)
Let us now considerncomplex Grassmann variablesχiand their com-
plex conjugates, ̄χi. We define

dnχdnχ ̄≡dχndχ ̄n...dχ 1 dχ ̄ 1. (44.35)
Then under a change of variable,χi=Jijχ′jand ̄χi=Kijχ ̄′j, we have

dnχdnχ ̄= (detJ)−^1 (detK)−^1 dnχ′dnχ ̄′. (44.36)
Note that we need not requireKij=Jij∗, because, as far as the integral is
concerned, it is does not matter whether or not ̄χiis the complex conjugate
ofχi.
We now have enough information to evaluate

∫
dnχdnχ ̄exp(χ†Mχ),
whereMis a general complex matrix. We make the change of variable

44: Formal Development of Fermionic Path Integrals 281

χ=Uχ′ andχ†=χ′†V, whereU andV are unitary matrices with the
property thatV MUis diagonal with positive real entriesmi. Then we get

∫
dnχdnχ ̄exp(χ†Mχ) = (detU)−^1 (detV)−^1
∏n
i=1
∫
dχidχ ̄iexp(miχ ̄iχi)
= (detU)−^1 (detV)−^1
∏n
i=1
mi
= detM. (44.37)
This can be compared to the analogous integral for commutingcomplex
variableszi= (xi+iyi)/

√
2 and ̄z= (xi−iyi)/
√
2, withdnz dnz ̄=dnxdny,
namely ∫

dnz dn ̄zexp(−z†Mz) = (2π)n(detM)−^1. (44.38)
We can now generalize eqs. (44.26) and (44.37) by shifting the integra-
tion variables, and using shift invariance of the integrals. Thus, by making
the replacementψ→ψ−M−^1 ηin eq. (44.26), we get
∫
dnψexp(^12 ψTMψ+ηTψ) = (detM)^1 /^2 exp(^12 ηTM−^1 η). (44.39)

(In verifying this, remember that M and its inverse are both antisym-
metric.) Similarly, by making the replacements χ → χ−M−^1 η and
χ†→χ†−η†M−^1 in eq. (44.37), we get
∫
dnχdnχ ̄exp(χ†Mχ+η†χ+χ†η) = (detM) exp(−η†M−^1 η). (44.40)

We can now see that eq. (44.1) is simply a particular case of eq. (44.40),
with the index on the complex Grassmann variable generalized to include
both the ordinary spin indexαand the continuous spacetime argumentx
of the field Ψα(x). Similarly, eq. (43.21) for the path integral for a free
Majorana field is simply a particular case of eq. (44.39). In both cases, the
determinant factors are constants (that is, independent ofthe fields and
sources) that we simply absorb into the overall normalization of the path
integral. We will meet determinants that cannot be so neatlyabsorbed in
sections 53 and 71.

45: The Feynman Rules for Dirac Fields 282

45 The Feynman Rules for Dirac Fields (10, 12, 41, 43)
Prerequisite: 10, 12, 41, 43
In this section we will derive the Feynman rules forYukawa theory, a theory
with a Dirac field Ψ (with massm) and a real scalar fieldφ(with mass
M), interacting via
L 1 =gφΨΨ, (45.1)

wheregis a coupling constant. In this section, we will be concernedwith
tree-level processes only, and so we omit renormalizingZfactors.
In four spacetime dimensions,φhas mass dimension [φ] = 1 and Ψ has
mass dimension [Ψ] =^32 ; thus the coupling constantg is dimensionless:
[g] = 0. As discussed in section 12, this is generally the most interesting
situation.
Note thatL 1 is invariant under the U(1) transformation Ψ→e−iαΨ,
as is the free Dirac lagrangian. Thus, the corresponding Noether current
ΨγμΨ is still conserved, and the associated charge Q(which counts the
number ofb-type particles minus the number ofd-type particles) is constant
in time.
We can think ofQas electric charge, and identify theb-type particle
as the electrone−, and thed-type particle as the positrone+. The scalar
particle is electrically neutral (and could, for example, be thought of as the
Higgs boson; see section 88).
We now use the general result of sections 9 and 43 to write

Z(η,η,J)∝exp
[
ig
∫
d^4 x
(
1
i
δ
δJ(x)
)(
i
δ
δηα(x)
)(
1
i
δ
δηα(x)
)]
Z 0 (η,η,J),
(45.2)
where

Z 0 (η,η,J) = exp
[
i
∫
d^4 xd^4 yη(x)S(x−y)η(y)
]
×exp
[
i
2
∫
d^4 xd^4 y J(x)∆(x−y)J(y)
]
, (45.3)
and

S(x−y) =
∫ d (^4) p
(2π)^4
(−p/+m)eip(x−y)
p^2 +m^2 −iǫ

, (45.4)
∆(x−y) =
∫ d (^4) k
(2π)^4
eik(x−y)
k^2 +M^2 −iǫ

(45.5)
are the appropriate Feynman propagators for the corresponding free fields.
We impose the normalizationZ(0, 0 ,0) = 1, and write

Z(η,η,J) = exp[iW(η,η,J)]. (45.6)
45: The Feynman Rules for Dirac Fields 283

(a)
(c) (d)
(b)
Figure 45.1: Tree contributions toiW(η,η,J) with four or fewer sources.
TheniW(η,η,J) can be expressed as a series of connected Feynman dia-
grams with sources.
We use a dashed line to stand for the scalar propagator^1 i∆(x−y),
and a solid line to stand for the fermion propagator^1 iS(x−y). The only
allowed vertex joins two solid lines and one dashed line; theassociated
vertex factor isig. The blob at the end of a dashed line stands for theφ
sourcei

∫
d^4 xJ(x), and the blob at the end of a solid line for either the Ψ
sourcei

∫
d^4 xη(x), or theΨ sourcei
∫
d^4 xη(x). To tell which is which, we
adopt the “arrow rule” of problem 9.3: the blob stands fori

∫
d^4 xη(x) if the
arrow on the attached line pointsawayfrom the blob, and the blob stands
fori

∫
d^4 xη(x) if the arrow on the attached line pointstowardsthe blob.
BecauseL 1 involves one Ψ and oneΨ, we also have the rule that, at each
vertex,one arrow must point towards the vertex, and one away. The first
few tree diagrams that contribute toiW(η,η,J) are shown in fig. (45.1). We
omit tadpole diagrams; as inφ^3 theory, these can be cancelled by shifting
theφfield, or, equivalently, adding a term linear inφ toL. The LSZ
formula is valid only after all tadpole diagrams have been cancelled in this
way.
The spin indices on the fermionic sources and propagators are all con-
tracted in the obvious way. For example, the complete expression corre-
sponding to fig. (45.1)(b) is

Fig. (45.1)(b) =i^3
(
1
i
) 3
(ig)
∫
d^4 xd^4 y d^4 z d^4 w
×
[
η(x)S(x−y)S(y−z)η(z)
]
×∆(y−w)J(w). (45.7)
Our main purpose in this section is to compute the tree-levelamplitudes
45: The Feynman Rules for Dirac Fields 284

w 1 ww x 2
z 1 z 2
y 2 w 1 ww x
z z
y
2 1
Figure 45.2: Diagrams corresponding to eq. (45.8).
for various two-body elastic scattering processes, such ase−φ→e−φand
e+e−→φφ; for these, we will need to evaluate the tree-level contributions
to connected correlation functions of the form〈 0 |TΨΨφφ| 0 〉C. Other pro-
cesses of interest includee−e−→e−e−ande+e−→e+e−; for these, we
will need to evaluate the tree-level contributions to connected correlation
functions of the form〈 0 |TΨΨΨΨ| 0 〉C.
For〈 0 |TΨΨφφ| 0 〉C, the relevant tree-level contribution toiW(η,η,J)
is given by fig. (45.1)(c). We have

〈 0 |TΨα(x)Ψβ(y)φ(z 1 )φ(z 2 )| 0 〉C
=
1
i
δ
δηα(x)
i
δ
δηβ(y)
1
i
δ
δJ(z 1 )
1
i
δ
δJ(z 2 )
iW(η,η,J)
∣∣
∣
η=η=J=0
=
(
1
i
) 5
(ig)^2
∫
d^4 w 1 d^4 w 2
×[S(x−w 1 )S(w 1 −w 2 )S(w 2 −y)]αβ
×∆(z 1 −w 1 )∆(z 2 −w 2 )
+
(
z 1 ↔z 2
)
+O(g^4 ). (45.8)
The corresponding diagrams, with sources removed, are shown in fig. (45.2).
For〈 0 |TΨΨΨΨ| 0 〉C, the relevant tree-level contribution toiW(η,η,J)
is given by fig. (45.1)(d), which has a symmetry factorS= 2. We have

〈 0 |TΨα 1 (x 1 )Ψβ 1 (y 1 )Ψα 2 (x 2 )Ψβ 2 (y 2 )| 0 〉C
=
1
i
δ
δηα 1 (x 1 )
i
δ
δηβ 1 (y 1 )
1
i
δ
δηα 2 (x 2 )
i
δ
δηβ 2 (y 2 )
iW(η,η,J)
∣∣
∣η=η=J=0.
(45.9)
The twoηderivatives can act on the twoη’s in the diagram in two different
ways; ditto for the twoηderivatives. This results in four different terms,
but two of them are algebraic duplicates of the other two; this duplication
cancels the symmetry factor (which is a general result for tree diagrams).

45: The Feynman Rules for Dirac Fields 285

y x
y x
w
2 w 2 2
1 1 1 y x
y x
w
2 w 2
1 1
1
2
Figure 45.3: Diagrams corresponding to eq. (45.10).
We get

〈 0 |TΨα 1 (x 1 )Ψβ 1 (y 1 )Ψα 2 (x 2 )Ψβ 2 (y 2 )| 0 〉C
=
(
1
i
) 5
(ig)^2
∫
d^4 w 1 d^4 w 2
×[S(x 1 −w 1 )S(w 1 −y 1 )]α 1 β 1
×∆(w 1 −w 2 )
×[S(x 2 −w 2 )S(w 2 −y 2 )]α 2 β 2
−
(
(y 1 ,β 1 )↔(y 2 ,β 2 )
)
+O(g^4 ). (45.10)
The corresponding diagrams, with sources removed, are shown in fig. (45.3).
Note that we now have arelative minus signbetween the two diagrams,
due to the anticommutation of the derivatives with respect toη.
In general, the overall sign for a diagram can be determined by the
following procedure. First, draw each diagram with all the fermion lines
horizontal, with their arrows pointing from left to right, and with the left
endpoints labeled in the same fixed order (from top to bottom). Next, in
each diagram, note the ordering (from top to bottom) of the labels on the
right endpoints of the fermion lines. If this ordering is an even permutation
of an arbitrarily chosen fixed ordering, then the sign of thatdiagram is
positive, and if it is an odd permutation, the sign is negative. (This rule
arises because endpoints with arrows pointing away from thevertex come
from derivatives with respect toηthat anticommute. Of course, we could
equally well put the right endpoints in a fixed order, and get the sign from
the permutation of the left endpoints, which come from derivatives with
respect toηthat anticommute.) Also, in loop diagrams, a closed fermion
loop yields an extra minus sign; we will discuss this rule in section 51.
Let us now consider a particular scattering process:e−φ→e−φ. The
scattering amplitude is

〈f|i〉=〈 0 |Ta(k′)outbs′(p′)outb†s(p)ina†(k)in| 0 〉. (45.11)
Next we make the replacements

b†s(p)in→i
∫
d^4 yΨ(y)(+i
←
∂/+m)us(p)e+ipy, (45.12)
45: The Feynman Rules for Dirac Fields 286

p k
k k
p p+k p
k k
p p
Figure 45.4: Diagrams fore−φ→e−φ, corresponding to eq. (45.16).
bs′(p′)out→i
∫
d^4 x e−ip
′x
us′(p′)(−i∂/+m)Ψ(x), (45.13)
a†(k)in→i
∫
d^4 z 1 e+ikz^1 (−∂^2 +m^2 )φ(z 1 ), (45.14)
a(k′)out→i
∫
d^4 z 2 e−ik
′z 2
(−∂^2 +m^2 )φ(z 2 ) (45.15)
in eq. (45.11), and then use eq. (45.8). The wave operators (either Klein-
Gordon or Dirac) act on the external propagators, and convert them to
delta functions. After using eqs. (45.4) and (45.5) for the internal propa-
gators, all dependence on the various spacetime coordinates is in the form
of plane-wave factors, as in section 10. Integrating over the internal co-
ordinates then generates delta functions that conserve four-momentum at
each vertex. The only new feature arises from the spinor factorsus(p) and
us′(p′). We find thatus(p) is associated with the external fermion line
whose arrow pointstowardsthe vertex, and thatus′(p′) is associated with
the external fermion line whose arrow pointsawayfrom the vertex. We can
therefore draw the momentum-space diagrams of fig. (45.4). Since there is
only one fermion line in each diagram, the relative sign is positive. The
tree-levele−φ→e−φscattering amplitude is then given by

iTe−φ→e−φ=^1 i(ig)^2 us′(p′)
[
−p/−/k+m
−s+m^2
+
−p/+ /k′+m
−u+m^2
]
us(p), (45.16)
wheres=−(p+k)^2 andu=−(p−k′)^2. (We can safely ignore theiǫ’s in the
propagators, because their denominators cannot vanish forany physically
allowed values ofsandu.)
Next consider the processe+φ→e+φ. We now have

〈f|i〉=〈 0 |Ta(k′)outds′(p′)outd†s(p)ina†(k)in| 0 〉. (45.17)
The relevant replacements are

d†s(p)in→ −i
∫
d^4 x e+ipxvs(p)(−i∂/+m)Ψ(x), (45.18)
45: The Feynman Rules for Dirac Fields 287

p k
k k
p p+k p
k k
p p
Figure 45.5: Diagrams fore+φ→e+φ, corresponding to eq. (45.22).
ds′(p′)out→ −i
∫
d^4 yΨ(y)(+i
←
∂/+m)vs′(p′)e−ipy, (45.19)
a†(k)in→i
∫
d^4 z 1 e+ikz^1 (−∂^2 +m^2 )φ(z 1 ), (45.20)
a(k′)out→i
∫
d^4 z 2 e−ikz^2 (−∂^2 +m^2 )φ(z 2 ). (45.21)
We substitute these into eq. (45.17), and then use eq. (45.8). This ulti-
mately leads to the momentum-space Feynman diagrams of fig. (45.5). Note
that we must now label the external fermion lines withminustheir four-
momenta; this is characteristic ofd-type particles. (The same phenomenon
occurs for a complex scalar field; see problem 10.2.) Regarding the spinor
factors, we find that−vs(p) is associated with the external fermion line
whose arrow pointsawayfrom the vertex, and−vs′(p′) with the external
fermion line whose arrow pointstowardsthe vertex. The minus signs at-
tached to eachvandvcan be consistently dropped, however, as they only
affect the overall sign of the amplitude (and not the relativesigns among
contributing diagrams). The tree-level expression for thee+φ→e+φam-
plitude is then

iTe+φ→e+φ=^1 i(ig)^2 vs(p)
[
p/−k/′+m
−u+m^2
+
p/+ /k+m
−s+m^2
]
vs′(p′), (45.22)
where agains=−(p+k)^2 andu=−(p−k′)^2.
After working out a few more of these (you might try your hand at
some of them before reading ahead), we can abstract the following set of
Feynman rules.

For eachincoming electron, draw a solid line with an arrow pointed
towardsthe vertex, and label it with the electron’s four-momentum,
pi.
For eachoutgoing electron, draw a solid line with an arrow pointed
awayfrom the vertex, and label it with the electron’s four-momentum,
p′i.
45: The Feynman Rules for Dirac Fields 288

For eachincoming positron, draw a solid line with an arrow pointed
away from the vertex, and label it withminusthe positron’s four-
momentum,−pi.
For eachoutgoing positron, draw a solid line with an arrow pointed
towardsthe vertex, and label it withminusthe positron’s four-momentum,
−p′i.
For eachincoming scalar, draw a dashed line with an arrow pointed
towardsthe vertex, and label it with the scalar’s four-momentum,ki.
For eachoutgoing scalar, draw a dashed line with an arrow pointed
awayfrom the vertex, and label it with the scalar’s four-momentum,
k′i.
The only allowed vertex joins two solid lines, one with an arrow point-
ing towards it and one with an arrow pointing away from it, andone
dashed line (whose arrow can point in either direction). Using this
vertex, join up all the external lines, including extra internal lines as
needed. In this way, draw all possible diagrams that aretopologically
inequivalent.
Assign each internal line its own four-momentum. Think ofthe four-
momenta as flowing along the arrows, and conserve four-momentum
at each vertex. For a tree diagram, this fixes the momenta on all the
internal lines.
The value of a diagram consists of the following factors:
for each incoming or outgoing scalar, 1;
for each incoming electron,usi(pi);
for each outgoing electron,us′i(p′i);
for each incoming positron,vsi(pi);
for each outgoing positron,vs′i(p′i);
for each vertex,ig;
for each internal scalar,−i/(k^2 +M^2 −iǫ);
for each internal fermion,−i(−/p+m)/(p^2 +m^2 −iǫ).
Spinor indices are contracted by starting at one end of a fermion line:
specifically, the end that has the arrow pointing away from the vertex.
The factor associated with the external line is eitheruorv. Go along
the complete fermion line, following the arrows backwards,and write
down (in order from left to right) the factors associated with the
45: The Feynman Rules for Dirac Fields 289

p 2 k 2 1
p 1 k 1
p 1 k 1
p 2 k 2
p 1 k 1
p 1 k 1
p 2 k
p 1 k
p 1 k
2
2
Figure 45.6: Diagrams fore+e−→φφ, corresponding to eq. (45.23).
vertices and propagators that you encounter. The last factor is either
auorv. Repeat this procedure for the other fermion lines, if any.
The overall sign of a tree diagram is determined by drawing all con-
tributing diagrams in a standard form: all fermion lines horizontal,
with their arrows pointing from left to right, and with the left end-
points labeled in the same fixed order (from top to bottom); ifthe
ordering of the labels on the right endpoints of the fermion lines in a
given diagram is an even (odd) permutation of an arbitrarilychosen
fixed ordering, then the sign of that diagram is positive (negative).
The value ofiT (at tree level) is given by a sum over the values of
the contributing diagrams.
There are additional rules for counterterms and loops; in particular, each
closed fermion loop contributes an extra minus sign. We willpostpone
discussion of loop corrections to section 51.
Let us apply these rules toe+e−→φφ. Let the initial electron and
positron have four-momentap 1 andp 2 , respectively, and the two final
scalars have four-momentak 1 ′ andk′ 2. The relevant diagrams are shown
in fig. (45.6); there is only one fermion line, and so the relative sign is
positive. The result is

iTe+e−→φφ=^1 i(ig)^2 vs 2 (p 2 )
[
−p/ 1 + /k′ 1 +m
−t+m^2
+
−p/ 1 + /k′ 2 +m
−u+m^2
]
us 1 (p 1 ),
(45.23)
wheret=−(p 1 −k′ 1 )^2 andu=−(p 1 −k 2 ′)^2.
Next, consider e−e− → e−e−. Let the initial electrons have four-
momentap 1 andp 2 , and the final electrons have four-momentap′ 1 and
p′ 2. The relevant diagrams are shown in fig. (45.7), and according to rule
#11 the relative sign is negative. Thus the result is

iTe−e−→e−e−=^1 i(ig)^2
[
(u 1 ′u 1 )(u 2 ′u 2 )
−t+M^2
−
(u 2 ′u 1 )(u 1 ′u 2 )
−u+M^2
]
, (45.24)
45: The Feynman Rules for Dirac Fields 290

2
p 1 p 1

p 1 p 1 p 1

p 2 p 2 p

p p 2

p 1

1
2
p

Figure 45.7: Diagrams fore−e−→e−e−, corresponding to eq. (45.24).
p 1

p 1 p 1

p 2 p 2

p 1 p
1
p 2

p 1

p 2

p 1 +p 2

Figure 45.8: Diagrams fore+e−→e+e−, corresponding to eq. (45.25).
whereu 1 is short forus 1 (p 1 ), etc., andt=−(p 1 −p′ 1 )^2 ,u=−(p 1 −p′ 2 )^2.
One more: e+e−→e+e−. Let the initial electron and positron have
four-momentap 1 andp 2 , respectively, and the final electron and positron
have four-momenta p′ 1 andp′ 2 , respectively. The relevant diagrams are
shown in fig. (45.8). If we redraw them in the the standard formof rule
#11, as shown in fig. (45.9), we see that the relative sign is negative. Thus
the result is

iTe+e−→e+e−=^1 i(ig)^2
[
(u 1 ′u 1 )(v 2 v′ 2 )
−t+M^2
−
(v 2 u 1 )(u 1 ′v 2 ′)
−u+M^2
]
, (45.25)
p 1 p 2

p 1 p 1

p 2 p 2 p 2 p 1

p 1

p 1 p 2

p 1

Figure 45.9: Same as fig. (45.8), but with the diagrams redrawn in the
standard form given in rule #11.

45: The Feynman Rules for Dirac Fields 291

wheres=−(p 1 +p 2 )^2 andt=−(p 1 −p′ 1 )^2.

Problems
45.1) a) Determine howφ(x) must transform under parity, time reversal,
and charge conjugation in order for these to all be symmetries of the
theory. (Prerequisite: 40)
b) Same question, but with the interaction given byL 1 =igφΨγ 5 Ψ
instead of eq. (45.1).

45.2) Use the Feynman rules to write down (at tree level)iT for the pro-
cessese+e+→e+e+andφφ→e+e−.

46: Spin Sums 292

46 Spin Sums (45)
Prerequisite: 45
In the last section, we calculated various tree-level scattering amplitudes in
Yukawa theory. For example, fore−φ→e−φwe found

T =g^2 us′(p′)
[
−p/−k/+m
−s+m^2
+
−p/+ /k′+m
−u+m^2
]
us(p), (46.1)
wheres=−(p+k)^2 andu=−(p−k′)^2. In order to compute the cor-
responding cross section, we must evaluate|T|^2 =TT∗. We begin by
simplifying eq. (46.1) a little; we use (/p+m)us(p) = 0 to replace the−p/in
each numerator withm. We then abbreviate eq. (46.1) as

T =u′Au , (46.2)
where

A≡g^2
[
−/k+ 2m
m^2 −s
+
/k′+ 2m
m^2 −u
]
. (46.3)

Then we have
T∗=T =u′Au=uAu′, (46.4)

where in generalA≡βA†β, and, for the particularAof eq. (46.3),A=A.
Thus we have

|T|^2 = (u′Au)(uAu′)
=
∑
αβγδ
u′αAαβuβuγAγδu′δ
=
∑
αβγδ
u′δu′αAαβuβuγAγδ
= Tr
[
(u′u′)A(uu)A
]
. (46.5)

Next, we use a result from section 38:

us(p)us(p) =^12 (1−sγ 5 /z)(−p/+m), (46.6)
wheres=±tells us whether the spin is up or down along the spin quan-
tization axisz. We then have

|T|^2 =^14 Tr
[
(1−s′γ 5 /z′)(−p/′+m)A(1−sγ 5 /z)(−p/+m)A
]
. (46.7)

We now simply need to take traces of products of gamma matrices; we will
work out the technology for this in the next section.

46: Spin Sums 293

However, in practice, we are often not interested in (or are unable to
easily measure or prepare) the spin states of the scatteringparticles. Thus,
if we know that an electron with momentump′landed in our detector, but
know nothing about its spin, we shouldsum|T|^2 over the two possible spin
states of this outgoing electron. Similarly, if the spin state of the initial
electron is not specially prepared for each scattering event, then we should
average|T|^2 over the two possible spin states of this initial electron. Then
we can use ∑

s=±
us(p)us(p) =−p/+m (46.8)
in place of eq. (46.6).
Let us, then, take|T|^2 , sum over all final spins, and average over all
initial spins, and call the result〈|T|^2 〉. In the present case, we have

〈|T|^2 〉 ≡^12
∑
s,s′
|T|^2
=^12 Tr
[
(−p/′+m)A(−p/+m)A
]
, (46.9)
which is much less cumbersome than eq. (46.7).
Next let’s try something a little harder, namelye+e−→e+e−. We
found in section 45 that

T =g^2
[
(u 1 ′u 1 )(v 2 v′ 2 )
M^2 −t
−
(v 2 u 1 )(u 1 ′v 2 ′)
M^2 −s
]
. (46.10)

We then have

T =g^2
[
(u 1 u′ 1 )(v 2 ′v 2 )
M^2 −t
−
(u 1 v 2 )(v 2 ′u′ 1 )
M^2 −s
]
. (46.11)

When we multiplyT byT, we will get four terms. We want to arrange the
factors in each of them so that everyuand everyvstands just to the left
of the correspondinguandv. In this way, we get

|T|^2 = +
g^4
(M^2 −t)^2
Tr
[
u 1 u 1 u′ 1 u 1 ′
]
Tr
[
v′ 2 v 2 ′v 2 v 2
]
+
g^4
(M^2 −s)^2
Tr
[
u 1 u 1 v 2 v 2
]
Tr
[
v′ 2 v 2 ′u′ 1 u 1 ′
]
−
g^4
(M^2 −t)(M^2 −s)
Tr
[
u 1 u 1 v 2 v 2 v 2 ′v 2 ′u′ 1 u 1 ′
]
−
g^4
(M^2 −s)(M^2 −t)
Tr
[
u 1 u 1 u′ 1 u 1 ′v 2 ′v 2 ′v 2 v 2
]
. (46.12)

46: Spin Sums 294

Then we average over initial spins and sum over final spins, and use eq. (46.8)
and ∑

s=±
vs(p)vs(p) =−p/−m. (46.13)
We then must evaluate traces of products of up to four gamma matrices.

47: Gamma Matrix Technology 295

47 Gamma Matrix Technology (36)
Prerequisite: 36
In this section, we will learn some tricks for handling gammamatrices. We
need the following information as a starting point:

{γμ,γν}=− 2 gμν, (47.1)
γ 52 = 1, (47.2)
{γμ,γ 5 }= 0, (47.3)
Tr 1 = 4. (47.4)
Now consider the trace of the product ofngamma matrices. We have

Tr[γμ^1 ...γμn] = Tr[γ 52 γμ^1 γ 52 ...γ 52 γμn]
= Tr[(γ 5 γμ^1 γ 5 )...(γ 5 γμnγ 5 )]
= Tr[(−γ^25 γμ^1 )...(−γ 52 γμn)]
= (−1)nTr[γμ^1 ...γμn]. (47.5)
We used eq. (47.2) to get the first equality, the cyclic property of the trace
for the second, eq. (47.3) for the third, and eq. (47.2) againfor the fourth.
Ifnis odd, eq. (47.5) tells us that this trace is equal to minus itself, and
must therefore be zero:

Tr[ odd # ofγμ’s ] = 0. (47.6)
Similarly,
Tr[γ 5 ( odd # ofγμ’s ) ] = 0. (47.7)
Next, consider Tr[γμγν]. We have

Tr[γμγν] = Tr[γνγμ]
=^12 Tr[γμγν+γνγμ]
=−gμνTr 1
=− 4 gμν. (47.8)
The first equality follows from the cyclic property of the trace, the second
averages the left- and right-hand sides of the first, the third uses eq. (47.1),
and the fourth uses eq. (47.4).
A slightly nicer way of expressing eq. (47.8) is to introducetwo arbitrary
four-vectorsaμandbμ, and write

Tr[/a/b] =−4(ab), (47.9)
47: Gamma Matrix Technology 296

where /a=aμγμ, /b=bμγμ, and (ab) =aμbμ.
Next consider Tr[/a/b/c/d]. We evaluate this by moving /ato the right, using
eq. (47.1), which is now more usefully written as

/a/b=−/b/a−2(ab). (47.10)
Using this repeatedly, we have

Tr[/a/b/c/d] =−Tr[/b/a/c/d]−2(ab)Tr[/c/d]
= +Tr[/b/c/a/d] + 2(ac)Tr[/b/d]−2(ab)Tr[/c/d]
=−Tr[/b/c/d/a]−2(ad)Tr[/b/c] + 2(ac)Tr[/b/d]−2(ab)Tr[/c/d].(47.11)
Now we note that the first term on the right-hand side of the last line is,
by the cyclic property of the trace, equal to minus the left-hand side. We
can then move this term to the left-hand side to get

2 Tr[/a/b/c/d] =−2(ad)Tr[/b/c] + 2(ac)Tr[/b/d]−2(ab)Tr[/c/d]. (47.12)
Finally, we evaluate each Tr[/a/b] with eq. (47.9), and divide by two:

Tr[/a/b/c/d] = 4
[
(ad)(bc)−(ac)(bd) + (ab)(cd)
]
. (47.13)

This is our final result for this trace.
Clearly, we can use the same technique to evaluate the trace of the
product of any even number of gamma matrices.
Next, let’s consider traces that involveγ 5 ’s andγμ’s. Since{γ 5 ,γμ}= 0,
we can always bring all theγ 5 ’s together by moving them through theγμ’s
(generating minus signs as we go). Then, sinceγ 52 = 1, we end up with
either oneγ 5 or none. So we need only consider Tr[γ 5 γμ^1 ...γμn]. And,
according to eq. (47.7), we need only be concerned with evenn.
Recall that an explicit formula forγ 5 is

γ 5 =iγ^0 γ^1 γ^2 γ^3. (47.14)
Eq. (47.13) then implies
Trγ 5 = 0. (47.15)

Similarly, we can show that

Tr[γ 5 γμγν] = 0. (47.16)
Finally, consider Tr[γ 5 γμγνγργσ]. The only way to get a nonzero result is to
have the four vector indices take on four different values. Ifwe consider the

47: Gamma Matrix Technology 297

special case Tr[γ 5 γ^3 γ^2 γ^1 γ^0 ], plug in eq. (47.14), and then use (γi)^2 =− 1
and (γ^0 )^2 = 1, we geti(−1)^3 Tr 1 =− 4 i, or equivalently

Tr[γ 5 γμγνγργσ] =− 4 iεμνρσ, (47.17)
whereε^0123 =ε^3210 = +1.
Another category of gamma matrix combinations that we will eventually
encounter isγμ/a...γμ. The simplest of these is

γμγμ=gμνγμγν
=^12 gμν{γμ,γν}
=−gμνgμν
=−d. (47.18)
To get the second equality, we used the fact thatgμν is symmetric, and
so only the symmetric part ofγμγνcontributes. In the last line,dis the
number of spacetime dimensions. Of course, our entire spinor formalism
has been built aroundd= 4, but we will need formal results ford= 4−ε
when we dimensionally regulate loop diagrams involving fermions.
We move on to evaluate

γμ/aγμ=γμ(−γμ/a− 2 aμ)
=−γμγμ/a−2/a
= (d−2)/a. (47.19)
We continue with
γμ/a/bγμ= 4(ab)−(d−4)/a/b (47.20)

and
γμ/a/b/cγμ= 2/c/b/a+ (d−4)/a/b/c; (47.21)

the derivations are left as an exercise.

Problems
47.1) Verify eq. (47.16).

47.2) Verify eqs. (47.20) and (47.21).

47.3) Show that the most general 4×4 matrix can be written as a linear
combination (with complex coefficients) of 1,γμ,Sμν,γμγ 5 , andγ 5 ,
where 1 is the identity matrix andSμν=i 4 [γμ,γν]. Hint: ifAandB
are two different members of this set, prove linear independence by
showing that TrA†B= 0 vanishes. Then count.

48: Spin-Averaged Cross Sections 298

48 Spin-Averaged Cross Sections (46, 47)
Prerequisite: 46, 47
In section 46, we computed|T|^2 for (among other processes)e+e−→e+e−.
We take the incoming and outgoing electrons to have momentap 1 andp′ 1 ,
respectively, and the incoming and outgoing positrons to have momentap 2
andp′ 2 , respectively. We havep^2 i =p′i^2 =−m^2 , wheremis the electron
(and positron) mass. The Mandelstam variables are

s=−(p 1 +p 2 )^2 =−(p′ 1 +p′ 2 )^2 ,
t=−(p 1 −p′ 1 )^2 =−(p 2 −p′ 2 )^2 ,
u=−(p 1 −p′ 2 )^2 =−(p 2 −p′ 1 )^2 , (48.1)
and they obeys+t+u= 4m^2. Our result was

|T|^2 =g^4
[
Φss
(M^2 −s)^2
−
Φst+ Φts
(M^2 −s)(M^2 −t)
+
Φtt
(M^2 −t)^2
]
, (48.2)
whereMis the scalar mass, and

Φss= Tr
[
u 1 u 1 v 2 v 2
]
Tr
[
v′ 2 v 2 ′u′ 1 u 1 ′
]
,
Φtt= Tr
[
u 1 u 1 u′ 1 u 1 ′
]
Tr
[
v′ 2 v 2 ′v 2 v 2
]
,
Φst= Tr
[
u 1 u 1 u′ 1 u 1 ′v 2 ′v 2 ′v 2 v 2
]
,
Φts= Tr
[
u 1 u 1 v 2 v 2 v 2 ′v 2 ′u′ 1 u 1 ′
]
. (48.3)
Next, we average over the two initial spins and sum over the two final
spins to get
〈|T|^2 〉=^14

∑
s 1 ,s 2 ,s′ 1 ,s′ 2 |T|
(^2). (48.4)
Then we use
∑
s=±
us(p)us(p) =−p/+m ,
∑
s=±
vs(p)vs(p) =−p/−m , (48.5)
to get
〈Φss〉=^14 Tr
[
(−p/ 1 +m)(−p/ 2 −m)
]
Tr
[
(−p/ 2 ′−m)(−/p 1 ′+m)
]
, (48.6)
〈Φtt〉=^14 Tr
[
(−p/ 1 +m)(−p/ 1 ′+m)
]
Tr
[
(−p/ 2 ′−m)(−p/ 2 −m)
]
, (48.7)
〈Φst〉=^14 Tr
[
(−p/ 1 +m)(−p/ 1 ′+m)(−p/ 2 ′−m)(−p/ 2 −m)
]
, (48.8)
〈Φts〉=^14 Tr
[
(−p/ 1 +m)(−p/ 2 −m)(−p/ 2 ′−m)(−p/ 1 ′+m)
]

. (48.9)

48: Spin-Averaged Cross Sections 299

It is now merely tedious to evaluate these traces with the technology of
section 47.
For example,

Tr
[
(−p/ 1 +m)(−p/ 2 −m)
]
= Tr[/p 1 p/ 2 ]−m^2 Tr 1
=−4(p 1 p 2 )− 4 m^2 , (48.10)
It is convenient to write four-vector products in terms of the Mandelstam
variables. We have

p 1 p 2 =p′ 1 p′ 2 =−^12 (s− 2 m^2 ),
p 1 p′ 1 =p 2 p′ 2 = +^12 (t− 2 m^2 ),
p 1 p′ 2 =p′ 1 p 2 = +^12 (u− 2 m^2 ), (48.11)
and so
Tr

[
(−p/ 1 +m)(−p/ 2 −m)
]
= 2s− 8 m^2. (48.12)
Thus, we can easily work out eqs. (48.6) and (48.7):

〈Φss〉= (s− 4 m^2 )^2 , (48.13)
〈Φtt〉= (t− 4 m^2 )^2. (48.14)
Obviously, if we start with〈Φss〉and make the swaps↔t, we get〈Φtt〉.
We could have anticipated this from eqs. (48.6) and (48.7): if we start with
the right-hand side of eq. (48.6) and make the swapp 2 ↔ −p′ 1 , we get
the right-hand side of eq. (48.7). But from eq. (48.11), we see that this
momentum swap is equivalent tos↔t.
Let’s move on to〈Φst〉and〈Φts〉. These two are also related byp 2 ↔
−p′ 1 , and so we only need to compute one of them. We have

〈Φst〉=^14 Tr[/p 1 p/ 1 ′p/ 2 ′p/ 2 ]
+^14 m^2 Tr[/p 1 /p 1 ′−p/ 1 p/ 2 ′−p/ 1 p/ 2 −p/ 1 ′p/ 2 ′−p/ 1 ′p/ 2 + /p 2 ′p/ 2 ] +^14 m^4 Tr 1
= (p 1 p′ 1 )(p 2 p′ 2 )−(p 1 p′ 2 )(p 2 p′ 1 ) + (p 1 p 2 )(p′ 1 p′ 2 )
−m^2 [p 1 p′ 1 −p 1 p′ 2 −p 1 p 2 −p′ 1 p′ 2 −p′ 1 p 2 +p 2 p′ 2 ] +m^4
=−^12 st+ 2m^2 u. (48.15)
To get the last line, we used eq. (48.11), and then simplified it as much as
possible vias+t+u= 4m^2. Since our result is symmetric ons↔t, we
have〈Φts〉=〈Φst〉.
Putting all of this together, we get

〈|T|^2 〉=g^4
[
(s− 4 m^2 )^2
(M^2 −s)^2
+
st− 4 m^2 u
(M^2 −s)(M^2 −t)
+
(t− 4 m^2 )^2
(M^2 −t)^2
]
. (48.16)

48: Spin-Averaged Cross Sections 300

This can then be converted to a differential cross section (inany frame) via
the formulae of section 11.
Let’s do one more: e−φ→e−φ. We take the incoming and outgoing
electrons to have momentapandp′, respectively, and the incoming and
outgoing scalars to have momentakandk′, respectively. We then have
p^2 =p′^2 =−m^2 andk^2 =k′^2 =−M^2. The Mandelstam variables are

s=−(p+k)^2 =−(p′+k′)^2 ,
t=−(p−p′)^2 =−(k−k′)^2 ,
u=−(p−k′)^2 =−(k−p′)^2 , (48.17)
and they obeys+t+u= 2m^2 + 2M^2. Our result in section 46 was

〈|T|^2 〉=^12 Tr
[
A(−p/+m)A(−p/′+m)
]
, (48.18)
where

A=g^2
[
−/k+ 2m
m^2 −s
+
/k′+ 2m
m^2 −u
]
. (48.19)

Thus we have

〈|T|^2 〉=g^4
[
〈Φss〉
(m^2 −s)^2
+
〈Φsu〉+〈Φus〉
(m^2 −s)(m^2 −u)
+
〈Φuu〉
(m^2 −u)^2
]
, (48.20)
where now

〈Φss〉=^12 Tr
[
(−p/′+m)(−/k+2m)(−/p+m)(−k/+2m)
]
, (48.21)
〈Φuu〉=^12 Tr
[
(−p/′+m)(+/k′+2m)(−p/+m)(+/k′+2m)
]
, (48.22)
〈Φsu〉=^12 Tr
[
(−p/′+m)(−/k+2m)(−/p+m)(+/k′+2m)
]
, (48.23)
〈Φus〉=^12 Tr
[
(−p/′+m)(+/k′+2m)(−p/+m)(−/k+2m)
]
. (48.24)

We can evaluate these in terms of the Mandelstam variables byusing our
trace technology, along with

pk=p′k′=−^12 (s−m^2 −M^2 ),
pp′= +^12 (t− 2 m^2 ),
kk′= +^12 (t− 2 M^2 ),
pk′=p′k= +^12 (u−m^2 −M^2 ). (48.25)
Examining eqs. (48.21) and (48.22), we see that〈Φss〉and〈Φuu〉are trans-
formed into each other byk↔−k′. Examining eqs. (48.23) and (48.24), we

48: Spin-Averaged Cross Sections 301

see that〈Φsu〉and〈Φus〉are also transformed into each other byk↔−k′.
From eq. (48.25), we see that this is equivalent tos↔u. Thus we need
only compute〈Φss〉and〈Φsu〉, and then takes↔uto get〈Φuu〉and〈Φus〉.
This is, again, merely tedious, and the results are

〈Φss〉=−su+m^2 (9s+u) + 7m^4 − 8 m^2 M^2 +M^4 , (48.26)
〈Φuu〉=−su+m^2 (9u+s) + 7m^4 − 8 m^2 M^2 +M^4 , (48.27)
〈Φsu〉= +su+ 3m^2 (s+u) + 9m^4 − 8 m^2 M^2 −M^4 , (48.28)
〈Φus〉= +su+ 3m^2 (s+u) + 9m^4 − 8 m^2 M^2 −M^4. (48.29)
Problems
48.1) The tedium of these calculations is greatly alleviated by making use of
a symbolic manipulation program like Mathematica or Maple. One
approach is brute force: compute 4×4 matrices like /pin the CM
frame, and take their products and traces. If you are familiar with a
symbolic-manipulation program, write one that does this. See if you
can verify eqs. (48.26–48.29).

48.2) Compute〈|T|^2 〉fore+e−→φφ. You should find that your result
is the same as that fore−φ→e−φ, but withs↔t, and an extra
overall minus sign. This relationship is known ascrossing symmetry.
There is an overall minus sign for each fermion that is moved from
the initial to the final state.

48.3) Compute〈|T|^2 〉fore−e−→e−e−. You should find that your result is
the same as that fore+e−→e+e−, but withs↔u. This is another
example of crossing symmetry.

48.4) Suppose thatM > 2 m, so that the scalar can decay to an electron-
positron pair.
a) Compute the decay rate, summed over final spins.
b) Compute|T|^2 for decay into an electron with spins 1 and a positron
with spins 2. Take the fermion three-momenta to be along thezaxis,
and let thex-axis be the spin-quantization axis. You should find
that|T|^2 = 0 ifs 1 =−s 2 , or ifM = 2m(so that the outgoing
three-momentum of each fermion is zero). Discuss this in light of
conservation of angular momentum and of parity. (Prerequisite: 40.)
c) Compute|T|^2 for decay into an electron with helicity s 1 and a
positron with helicitys 2. (See section 38 for the definition of helicity.)

48: Spin-Averaged Cross Sections 302

You should find that the decay rate is zero ifs 1 =−s 2. Discuss this
in light of conservation of angular momentum and of parity.
d) Now consider changing the interaction toL 1 =igφΨγ 5 Ψ, and com-
pute the spin-summed decay rate. Explain (in light of conservation of
angular momentum and of parity) why the decay rate is larger than
it was without theiγ 5 in the interaction.
e) Repeat parts (b) and (c) for the new form of the interaction, and
explain any differences in the results.
48.5) Thecharged pionπ−is represented by a complex scalar fieldφ, the
muon μ−by a Dirac fieldM, and themuon neutrinoνμby a spin-
projected Dirac fieldPLN, wherePL=^12 (1−γ 5 ). The charged pion
can decay to a muon and a muon antineutrino via the interaction

L 1 = 2c 1 GFfπ∂μφMγμPLN+ h.c. , (48.30)
wherec 1 is the cosine of theCabibbo angle,GFis theFermi constant,
andfπis thepion decay constant.
a) Compute the charged pion decay rate Γ.
b) The charged pion mass is mπ = 139.6 MeV, the muon mass is
mμ = 105.7 MeV, and the muon neutrino is massless. The Fermi
constant is measured in muon decay to beGF= 1. 166 × 10 −^5 GeV−^2 ,
and the cosine of the Cabibbo angle is measured in nuclear beta decays
to bec 1 = 0.974. The measured value of the charged pion lifetime is
2. 603 × 10 −^8 s. Determine the value offπin MeV. Your result is too
large by 0.8%, due to neglect of electromagnetic loop corrections.
49: The Feynman Rules for Majorana Fields 303

49 The Feynman Rules for Majorana Fields (45)
Prerequisite: 45
In this section we will deduce the Feynman rules for Yukawa theory, but
with a Majorana field instead of a Dirac field. We can think of the particles
associated with the Majorana field as massive neutrinos.
We have

L 1 =^12 gφΨΨ
=^12 gφΨTCΨ, (49.1)
where Ψ be a Majorana field (with massm),φis a real scalar field (with
massM), andgis a coupling constant. In this section, we will be concerned
with tree-level processes only, and so we omit renormalizingZfactors.
From section 41, we have the LSZ rules appropriate for a Majorana
field,

b†s(p)in→ −i
∫
d^4 x e+ipxvs(p)(−i/∂+m)Ψ(x) (49.2)
= +i
∫
d^4 xΨT(x)C(+i
←
∂/+m)us(p)e+ipx, (49.3)
bs′(p′)out→+i
∫
d^4 x e−ip
′x
us′(p′)(−i/∂+m)Ψ(x), (49.4)
=−i
∫
d^4 x e−ip
′x
ΨT(x)C(+i
←
∂/+m)vs′(p′)e−ip
′x
. (49.5)

Eq. (49.3) follows from eq. (49.2) by taking the transpose ofthe right-hand
side, and usingvs′(p′)T=−Cus′(p′) and (−i∂/+m)T=C(+i∂/+m)C−^1 ;
similarly, eq. (49.5) follows from eq. (49.4). Which form weuse depends on
convenience, and is best chosen on a diagram-by-diagram basis, as we will
see shortly.
Eqs. (49.2–49.5) lead us to compute correlation functions containing Ψ’s,
but notΨ’s. In position space, this leads to Feynman rules where the
fermion propagator is^1 iS(x−y)C−^1 , and theφΨΨ vertex isigC; the factor
of^12 inL 1 is canceled by a symmetry factor of 2! that arises from having
two identical Ψ fields inL 1. In a particular diagram, as we move along
a fermion line, theC−^1 in the propagator will cancel against theCin the
vertex, leaving over a finalC−^1 at one end. ThisC−^1 can be canceled by
aCfrom eq. (49.3) (for an incoming particle) or eq. (49.5) (foran outgoing
particle). On the other hand, for the other end of the same line, we should
use either eq. (49.2) (for an incoming particle) or eq. (49.4) (for an outgoing

49: The Feynman Rules for Majorana Fields 304

particle) to avoid introducing an extraCatthatend. In this way, we can
avoid ever having explicit factors ofCin our Feynman rules.^1
Using this approach, the Feynman rules for this theory are asfollows.

The total number of incoming and outgoing neutrinos is always even;
call this number 2n. Drawnsolid lines. Connect them with internal
dashed lines, using a vertex that joins one dashed and two solid lines.
Also, attach an external dashed line for each incoming or outgoing
scalar. In this way, draw all possible diagrams that aretopologically
inequivalent.
Draw arrows on each segment of each solid line; keep the arrow di-
rection continuous along each line.
Label each external dashed line with the momentum of an incoming
or outgoing scalar. If the particle is incoming, draw an arrow on the
dashed line that pointstowardsthe vertex; If the particle is outgoing,
draw an arrow on the dashed line that pointsawayfrom the vertex.
Label each external solid line with the momentum of an incoming or
outgoing neutrino, but include a minus sign with the momentum if (a)
the particle is incoming and the arrow pointsawayfrom the vertex, or
(b) the particle is outgoing and the arrow pointstowardsthe vertex.
Do this labeling of external lines in all possibleinequivalent ways.
Two diagrams are consideredequivalentif they can be transformed
into each other by reversing all the arrows on one or more fermion
lines, and correspondingly changing the signs of the external momenta
on each arrow-reversed line.
Assign each internal line its own four-momentum. Think ofthe four-
momenta as flowing along the arrows, and conserve four-momentum
at each vertex. For a tree diagram, this fixes the momenta on all the
internal lines.
The value of a diagram consists of the following factors:
for each incoming or outgoing scalar, 1;
for each incoming neutrino labeled with +pi,usi(pi);
for each incoming neutrino labeled with−pi,vsi(pi);
for each outgoing neutrino labeled with +p′i,us′i(p′i);
for each outgoing neutrino labeled with−p′i,vs′i(p′i);
(^1) This is not always possible if the Majorana fields interact with Dirac fields, and we
use the usual rules for the Dirac fields.

49: The Feynman Rules for Majorana Fields 305

p 2
p 1
k
p 1
p 2
k
Figure 49.1: Two equivalent diagrams forφ→νν.
for each vertex,ig;
for each internal scalar,−i/(k^2 +M^2 −iǫ);
for each internal fermion,−i(−/p+m)/(p^2 +m^2 −iǫ).
Spinor indices are contracted by starting at one end of a fermion
line: specifically, the end that has the arrow pointing away from the
vertex. The factor associated with the external line is eitheruorv.
Go along the complete fermion line, following the arrows backwards,
and writing down (in order from left to right) the factors associated
with the vertices and propagators that you encounter. The last factor
is either auorv. Repeat this procedure for the other fermion lines,
if any.
The overall sign of a tree diagram is determined by drawingall con-
tributing diagrams in a standard form: all fermion lines horizontal,
with their arrows pointing from left to right, and with the left end-
points labeled in the same fixed order (from top to bottom); ifthe
ordering of the labels on the right endpoints of the fermion lines in a
given diagram is an even (odd) permutation of an arbitrarilychosen
fixed ordering, then the sign of that diagram is positive (negative). To
compare two diagrams, it may be necessary to use the arrow-reversing
equivalence relation of rule #4; there is then an extra minussign for
each arrow-reversed line.
The value ofiTis given by a sum over the values of all these diagrams.
There are additional rules for counterterms and loops, but we will postpone
those to section 51.
Let’s look at the simplest process,φ→νν. There are two possible
diagrams for this, shown in fig. (49.1). However, according to rule #4,
these two diagrams are equivalent, and we should keep only one of them.
The first diagram yieldsiT 1 =igv 2 ′u′ 1 and the secondiT 2 =igv 1 ′u′ 2. Rule
#8 then implies that we should haveT 1 =−T 2. To check this, we note that
(after dropping primes to simplify the notation)

v 1 u 2 = [v 1 u 2 ]T
49: The Feynman Rules for Majorana Fields 306

2
p 1
p 1 p 1
p 2 p 2
p 1
p 2
p 2
p 1
p 2
p 2 p 1
p 1
p 1 p 2
p 1
p 1 p
Figure 49.2: Diagrams forνν→νν, corresponding to eq. (49.7).
=uT 2 vT 1
=v 2 C−^1 C−^1 u 1
=−v 2 u 1 , (49.6)
as required.
In general, for processes with a total of just two incoming and outgo-
ing neutrinos, such asνφ→νφorνν→φφ, these rules give (up to an
irrelevant overall sign) the same result foriT as we would get for the cor-
responding process in the Dirac case,e−φ→e−φore+e−→φφ. (Note,
however, that in the Dirac case, we haveL 1 =gφΨΨ, as compared with
L 1 =^12 gφΨΨ in the Majorana case.)
The differences between Dirac and Majorana fermions become more
pronounced forνν→νν. Now there arethreeinequivalent contributing
diagrams, shown in fig. (49.2). The corresponding amplitudecan be written
as

iT =^1 i(ig)^2
[
(u 1 ′u 1 )(u 2 ′u 2 )
−t+M^2
−
(u 2 ′u 1 )(u 1 ′u 2 )
−u+M^2
+
(v 2 u 1 )(u 1 ′v′ 2 )
−s+M^2
]
, (49.7)
wheres=−(p 1 +p 2 )^2 ,t=−(p 1 −p′ 1 )^2 andu=−(p 1 −p′ 2 )^2. After arbitrarily
assigning the first diagram a plus sign, the minus sign of the second diagram
follows from rule #8. To get the sign of the third diagram, we compare it
with the first. To do so, we reverse the arrow direction on the lower line
of the first diagram (which yields an extra minus sign), and then redraw
it in standard form. Comparing this modified first diagram with the third
diagram (and invoking rule #8) reveals a relative minus sign. Since the
modified first diagram has a minus sign from the arrow reversal, we conclude
that the third diagram has an overall plus sign.
After taking the absolute square of eq. (49.7), we can use relations like
eq. (49.6) on a term-by-term basis to put everything into a form that allows
the spin sums to be performed in the standard way. In fact, we have already
done all the necessary work in the Dirac case. Thes-s,s-t, andt-tterms in
〈|T|^2 〉forνν→ννare the same as those fore+e−→e+e−, while thet-t,

49: The Feynman Rules for Majorana Fields 307

t-u, andu-uterms are the same as those for the crossing-related process
e−e−→e−e−. Finally, thes-uterms can be obtained from thes-tterms
viat↔u, or equivalently from thet-uterms viat↔s. Thus the result is

〈|T|^2 〉=g^4
[
(s− 4 m^2 )^2
(M^2 −s)^2
+
st− 4 m^2 u
(M^2 −s)(M^2 −t)
+
(t− 4 m^2 )^2
(M^2 −t)^2
+
tu− 4 m^2 s
(M^2 −t)(M^2 −u)
+
(u− 4 m^2 )^2
(M^2 −u)^2
+
us− 4 m^2 t
(M^2 −u)(M^2 −s)
]
, (49.8)
which is neatly symmetric on permutations ofs,t, andu.

Problems
49.1) Let Ψ be a Dirac field (representing the electron and positron),X
be a Majorana field (represeting thephotino, the hypothetical super-
symmetric partner of the photon, with massm ̃γ), andELandERbe
two different complex scalar fields (representing the twoselectrons,
the hypothetical supersymmetric partners of the left-handed electron
and the right-handed electron, with massesML, andMR; note that
the subscripts L and R are just part of their names, and do not sig-
nify anything about their Lorentz transformation properties). They
interact via

L 1 =
√
2 eEL†XPLΨ +
√
2 eER†XPRΨ + h.c., (49.9)
whereα=e^2 / 4 π≃ 1 /137 is the fine-structure constant, andPL,R=
1
2 (1∓γ^5 ).
a) Write down the hermitian conjugate term explicitly.
b) Find the tree-level scattering amplitude fore+e− → ̃γ ̃γ. Hint:
there are four contributing diagrams, two each in thetanduchannels,
with exchange of eitherELorER.
c) Compute the spin-averaged differential cross section forthis process
in the case thatme(the electron mass) can be neglected, and|t|,|u|≪
ML =MR. Express it as a function ofs and the center-of-mass
scattering angleθ.
50: Massless Particles and Spinor Helicity 308

50 Massless Particles and Spinor Helicity (48)
Prerequisite: 48
Scattering amplitudes often simplify greatly if the particles are massless
(or can be approximated as massless because the Mandelstam variables all
have magnitudes much larger than the particle masses squared). In this
section we will explore this phenomenon for spin-one-half (and spin-zero)
particles. We will begin developing the technology ofspinor helicity, which
will prove to be of indispensible utility in Part III.
Recall from section 38 that theuspinors for a massless spin-one-half
particle obey
us(p)us(p) =^12 (1 +sγ 5 )(−p/), (50.1)

wheres=±specifies thehelicity, the component of the particle’s spin
measured along the axis specified by its three-momentum; in this notation
the helicity is^12 s. Thevspinors obey a similar relation,

vs(p)vs(p) =^12 (1−sγ 5 )(−p/). (50.2)
In fact, in the massless case, with the phase conventions of section 38,
we havevs(p) =u−s(p). Thus we can confine our discussion to u-type
spinors only, since we need merely change the sign ofsto accomodate
v-type spinors.
Consider auspinor for a particle of negative helicity. We have
u−(p)u−(p) =^12 (1−γ 5 )(−p/). (50.3)

Let us define
paa ̇≡pμσμaa ̇. (50.4)

Then we also have
paa ̇ =εacεa ̇c ̇pcc ̇=pμ ̄σμaa ̇. (50.5)

Then, using

γμ=
(
0 σμ
σ ̄μ 0
)
,^12 (1−γ 5 ) =
(
1 0
0 0
)
(50.6)
in eq. (50.3), we find

u−(p)u−(p) =
(
0 −paa ̇
0 0
)
. (50.7)

On the other hand, we know that the lower two components of u−(p)
vanish, and so we can write

u−(p) =
(
φa
0
)
. (50.8)

50: Massless Particles and Spinor Helicity 309

Hereφais a two-component numerical spinor; it is not an anticommuting
object. Such a commuting spinor is sometimes called atwistor. An explicit
numerical formula for it (verified in problem 50.2) is

φa=
√
2 ω
(
−sin(^12 θ)e−iφ
+ cos(^12 θ)
)
, (50.9)
whereθandφare the polar and azimuthal angles that specify the direction
of the three-momentump, andω=|p|. Barring eq. (50.8) yields

u−(p) = ( 0, φ∗a ̇), (50.10)
whereφ∗a ̇= (φa)∗. Now, combining eqs. (50.8) and (50.10), we get

u−(p)u−(p) =
(
0 φaφ∗a ̇
0 0
)
. (50.11)

Comparing with eq. (50.7), we see that

paa ̇=−φaφ∗a ̇. (50.12)
This expresses the four-momentum of the particle neatly in terms of the
twistor that describes its spin state. The essence of the spinor helicity
method is to treatφaas the fundamental object, and to express the parti-
cle’s four-momentum in terms of it, via eq. (50.12).
Given eq. (50.8), and the phase conventions of section 38, the positive-
helicity spinor is

u+(p) =
(
0
φ∗a ̇
)
, (50.13)
whereφ∗a ̇=εa ̇c ̇φ∗c ̇. Barring eq. (50.13) yields

u+(p) = (φa, 0 ). (50.14)
Computation ofu+(p)u+(p) via eqs. (50.13) and (50.14), followed by com-
parison with eq. (50.1) withs= +, then reproduces eq. (50.12), but with
the indices raised.
In fact, the decomposition ofpaa ̇ into the direct product of a twistor
and its complex conjugate is unique (up to an overall phase for the twistor).
To see this, useσμ= (I,~σ) to write

paa ̇=
(
−p^0 +p^3 p^1 −ip^2
p^1 +ip^2 −p^0 −p^3
)
. (50.15)

The determinant of this matrix is−(p^0 )^2 +p^2 , and this vanishes because
the particle is (by assumption) massless. Thuspaa ̇ has a zero eigenvalue.

50: Massless Particles and Spinor Helicity 310

Therefore, it can be written as a projection onto the eigenvector correspond-
ing to the nonzero eigenvalue. That is what eq. (50.12) represents, with the
nonzero eigenvalue absorbed into the normalization of the eigenvectorφa.
Let us now introduce some useful notation. Letpandkbe two four-
momenta, andφaandκathe corresponding twistors. We define the twistor
product
[pk]≡φaκa. (50.16)

Becauseφaκa=εacφcκa, and the twistors commute, we have

[kp] =−[pk]. (50.17)
From eqs. (50.8) and (50.14), we can see that

u+(p)u−(k) = [pk]. (50.18)
Similarly, let us define
〈pk〉≡φ∗a ̇κ∗a ̇. (50.19)

Comparing with eq. (50.16) we see that

〈pk〉= [k p]∗, (50.20)
which implies that this product is also antisymmetric,

〈k p〉=−〈pk〉. (50.21)
Also, from eqs. (50.10) and (50.13), we have

u−(p)u+(k) =〈pk〉. (50.22)
Note that the other two possible spinor products vanish:

u+(p)u+(k) =u−(p)u−(k) = 0. (50.23)
The twistor products〈pk〉and [pk] satisfy another important relation,

〈pk〉[k p] = (φ∗a ̇κ∗a ̇)(κaφa)
= (φ∗a ̇φa)(κaκ∗a ̇)
=paa ̇ kaa ̇
=− 2 pμkμ, (50.24)
where the last line follows from ̄σμaa ̇ σνaa ̇=− 2 gμν.

50: Massless Particles and Spinor Helicity 311

Let us apply this notation to the tree-level scattering amplitude for
e−φ→e−φin Yukawa theory, which we first computed in Section 44, and
which reads

Ts′s=g^2 us′(p′)
[
S ̃(p+k) +S ̃(p−k′)
]
us(p). (50.25)
For a massless fermion,S ̃(p) =−p/p/^2. If the scalar is also massless, then
(p+k)^2 = 2p·kand (p−k′)^2 =− 2 p·k′. Also, we can remove the /p’s in the
propagator numerators in eq. (50.25), because /pus(p) = 0. Thus we have

Ts′s=g^2 us′(p′)
[
−k/
2 p·k
+
−k/′
2 p·k′
]
us(p). (50.26)
Now consider the cases′=s= +. From eqs. (50.13), (50.14), and

−/k=
(
0 κaκ∗a ̇
κ∗a ̇κa 0
)
, (50.27)
we get

u+(p′)(−k/)u+(p) =φ′aκaκ∗a ̇φ∗a ̇
= [p′k]〈k p〉. (50.28)
Similarly, fors′=s=−, we find

u−(p′)(−/k)u−(p) =φ′∗a ̇κ∗a ̇κaφa
=〈p′k〉[k p], (50.29)
while fors′ 6 =s, the amplitude vanishes:

u−(p′)(−/k)u+(p) =u+(p′)(−/k)u−(p) = 0. (50.30)
Then, using eq. (50.24) on the denominators in eq. (50.26), we find

T++=−g^2
(
[p′k]
[pk]
+
[p′k′]
[pk′]
)
,
T−−=−g^2
(
〈p′k〉
〈pk〉
+
〈p′k′〉
〈pk′〉
)
, (50.31)
while
T+−=T−+= 0. (50.32)

Thus we have rather simple expressions for the fixed-helicity scattering
amplitudes in terms of twistor products.

50: Massless Particles and Spinor Helicity 312

Reference Notes
Spinor-helicity methods are discussed bySiegel.

Problems
50.1) Consider a bra-ket notation for twistors,

|p] =u−(p) =v+(p),
|p〉=u+(p) =v−(p),
[p|=u+(p) =v−(p),
〈p|=u−(p) =v+(p). (50.33)
We then have
〈k||p〉=〈k p〉,
[k||p] = [k p],
〈k||p] = 0,
[k||p〉= 0. (50.34)
a) Show that
−p/=|p〉[p|+|p]〈p|, (50.35)
wherepis any massless four-momentum.
b) Use this notation to rederive eqs. (50.28–50.30).
50.2) a) Use eqs. (50.9) and (50.15) to verify eq. (50.12).

b) Let the three-momentumpbe in the +ˆzdirection. Use eq. (38.12)
to computeu±(p) explicitly in the massless limit (corresponding to
the limitη→ ∞, where sinhη=|p|/m). Verify that, whenθ= 0,
your results agree with eqs. (50.8), (50.9), and (50.13).
50.3) Prove theSchouten identity,

〈pq〉〈r s〉+〈pr〉〈sq〉+〈ps〉〈q r〉= 0. (50.36)
Hint: note that the left-hand side is completely antisymmetric in the
three labelsq,r, ands, and that each corresponding twistor has only
two components.
50: Massless Particles and Spinor Helicity 313

50.4) Show that
〈pq〉[q r]〈r s〉[sp] = Tr^12 (1−γ 5 )/p/q/r/s , (50.37)
and evaluate the right-hand side.

50.5) a) Prove the useful identities

〈p|γμ|k] = [k|γμ|p〉, (50.38)
〈p|γμ|k]∗=〈k|γμ|p], (50.39)
〈p|γμ|p] = 2pμ, (50.40)
〈p|γμ|k〉= 0, (50.41)
[p|γμ|k] = 0. (50.42)
b) Extend the last two identies of part (a): show that the product
of an odd number of gamma matrices sandwiched between either〈p|
and|k〉or [p|and|k] vanishes. Also show that the product of an even
number of gamma matrices between either〈p|and|k] or [p|and|k〉
vanishes.
c) Prove the Fierz identities,
−^12 〈p|γμ|q]γμ=|q]〈p|+|p〉[q|, (50.43)
−^12 [p|γμ|q〉γμ=|q〉[p|+|p]〈q|. (50.44)
Now take the matrix element of eq. (50.44) between〈r|and|s] to get
another useful form of the Fierz identity,
[p|γμ|q〉〈r|γμ|s] = 2 [ps]〈q r〉. (50.45)
51: Loop Corrections in Yukawa Theory 314

51 Loop Corrections in Yukawa Theory (19, 40, 48)
Prerequisite: 19, 40, 48
In this section we will compute the one-loop corrections in Yukawa theory
with a Dirac field. The basic concepts are all the same as for a scalar field,
and so we will mainly be concerned with the extra technicalities arising
from spin indices and anticommutation.
First let us note that the general discussion of sections 18 and 29 leads
us to expect that we will need to add to the lagrangian all possible terms
whose coefficients have positive or zero mass dimension, and that respect
the symmetries of the original lagrangian. These include Lorentz symmetry,
the U(1) phase symmetry of the Dirac field, and the discrete symmetries
of parity, time reversal, and charge conjugation.
The mass dimensions of the fields (in four spacetime dimensions) are
[φ] = 1 and [Ψ] =^32. Thus any power ofφup toφ^4 is allowed. But there
are no additional required terms involving Ψ: the only candidates contain
eitherγ 5 (e.g.,iΨγ 5 Ψ) and are forbidden by parity, orC(e.g, ΨTCΨ) and
are forbidden by the U(1) symmetry.
Nevertheless, having to deal with the addition of three new terms (φ,
φ^3 ,φ^4 ) is annoying enough to prompt us to look for a simpler example.
Consider, then, a modified form of the Yukawa interaction,

LYuk=igφΨγ 5 Ψ. (51.1)
This interaction will conserve parity if and only ifφis a pseudoscalar:

P−^1 φ(x,t)P=−φ(−x,t). (51.2)
Then,φandφ^3 are odd under parity, and so we willnotneed to add them
toL. The one term we will need to add isφ^4.
Therefore, the theory we will consider is

L=L 0 +L 1 , (51.3)
L 0 =iΨ/∂Ψ−mΨΨ−^12 ∂μφ∂μφ−^12 M^2 φ^2 , (51.4)
L 1 =iZggφΨγ 5 Ψ− 241 Zλλφ^4 +Lct, (51.5)
Lct=i(ZΨ−1)Ψ/∂Ψ−(Zm−1)mΨΨ
−^12 (Zφ−1)∂μφ∂μφ−^12 (ZM−1)M^2 φ^2 (51.6)
whereλis a new coupling constant. We will use an on-shell renormaliza-
tion scheme. The lagrangian parametermis then the actual mass of the
electron. We will define the couplingsgandλas the values of appropri-
ate vertex functions when the external four-momenta vanish. Finally, the

51: Loop Corrections in Yukawa Theory 315

fields are normalized according to the requirements of the LSZ formula. In
practice, this means that the scalar and fermion propagators must have
appropriate poles with unit residue.
We will assume thatM < 2 m, so that the scalar is stable against decay
into an electron-positron pair. The exact scalar propagator (in momentum
space) can be then written in Lehmann-K ̈all ́en form as

∆ ̃(k^2 ) =^1
k^2 +M^2 −iǫ
+
∫∞
Mth^2
ds
ρ(s)
k^2 +s−iǫ
, (51.7)
where the spectral densityρ(s) is real and nonnegative. The threshold mass
Mthis either 2m(corresponding to the contribution of an electron-positron
pair) or 3M(corresponding to the contribution of three scalars; by parity,
there is no contribution from two scalars), whichever is less.
We can also write

∆ ̃(k^2 )−^1 =k^2 +M^2 −iǫ−Π(k^2 ), (51.8)
whereiΠ(k^2 ) is given by the sum of one-particle irreducible (1PI for short;
see section 14) diagrams with two external scalar lines, andthe external
propagators removed. The fact that∆ ̃(k^2 ) has a pole atk^2 =−M^2 with
residue one implies that Π(−M^2 ) = 0 and Π′(−M^2 ) = 0; this fixes the
coefficientsZφandZM.
All of this is mimicked for the Dirac field. When parity is conserved, the
exact propagator (in momentum space) can be written in Lehmann-K ̈all ́en
form as

̃S(/p) = −p/+m
p^2 +m^2 −iǫ
+
∫∞
m^2 th
ds
−pρ/ 1 (s) +
√
sρ 2 (s)
p^2 +s−iǫ
, (51.9)
where the spectral densitiesρ 1 (s) andρ 2 (s) are both real, andρ 1 (s) is non-
negative and greater thanρ 2 (s). The threshold massmthism+M(corre-
sponding to the contribution of a fermion and a scalar), which, by assump-
tion, is less than 3m(corresponding to the contribution of three fermions;
by Lorentz invariance, there is no contribution from two fermions).
Sincep^2 =−p/p/, we can rewrite eq. (51.9) as

̃S(/p) =^1
p/+m−iǫ
+
∫∞
m^2 th
ds
−/pρ 1 (s) +
√
sρ 2 (s)
(−p/+
√
s−iǫ)(/p+
√
s−iǫ)
, (51.10)
with the understanding that 1/(...) refers to the matrix inverse. However,
since /pis the only matrix involved, we can think ofS ̃(/p) as an analytic
function of the single variable /p. With this idea in mind, we see thatS ̃(/p)
has an isolated pole at /p=−mwith residue one. This residue corresponds
to the field normalization that is needed for the validity of the LSZ formula.

51: Loop Corrections in Yukawa Theory 316

l
k k k k
l
k k
k+l
Figure 51.1: The one-loop and counterterm corrections to the scalar prop-
agator in Yukawa theory.

We can also write the exact fermion propagator in the form
̃S(/p)−^1 = /p+m−iǫ−Σ(/p), (51.11)
whereiΣ(/p) is given by the sum of 1PI diagrams with two external fermion
lines, and the external propagators removed. The fact that ̃S(/p) has a pole
at /p=−mwith residue one implies that Σ(−m) = 0 and Σ′(−m) = 0; this
fixes the coefficientsZΨandZm.
We proceed to the diagrams. The Yukawa vertex carries a factor of
i(iZgg)γ 5 =−Zggγ 5. Since Zg = 1 +O(g^2 ), we can setZg= 1 in the
one-loop diagrams.
Consider first Π(k^2 ), which receives the one-loop (and counterterm)
corrections shown in fig. (51.1). The first diagram has a closed fermion loop.
As we will see in problem 51.1 (and section 53), anticommutation of the
fermion fields results in an extra factor of minus one for eachclosed fermion
loop. The spin indices on the propagators and vertices are contracted in
the usual way, following the arrows backwards. Since the loop closes on
itself, we end up with a trace over the spin indices. Thus we have

iΠΨ loop(k^2 ) = (−1)(−g)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Tr
[
S ̃(/ℓ+/k)γ 5 S ̃(/ℓ)γ 5
]
, (51.12)
where
S ̃(/p) = −p/+m
p^2 +m^2 −iǫ

(51.13)
is the free fermion propagator in momentum space.
We now proceed to evaluate eq. (51.12). We have

Tr[(−/ℓ−/k+m)γ 5 (−/ℓ+m)γ 5 ] = Tr[(−/ℓ−/k+m)(+/ℓ+m)]
= 4[(ℓ+k)ℓ+m^2 ]
≡ 4 N. (51.14)
51: Loop Corrections in Yukawa Theory 317

The first equality follows fromγ^25 = 1 andγ 5 pγ/ 5 =−p/.
Next we combine the denominators with Feynman’s formula. Suppress-
ing theiǫ’s, we have

1
(ℓ+k)^2 +m^2
1
ℓ^2 +m^2
=
∫ 1
0
dx
1
(q^2 +D)^2
, (51.15)
whereq=ℓ+xkandD=x(1−x)k^2 +m^2.
We then change the integration variable in eq. (51.12) fromℓtoq; the
result is

iΠΨ loop(k^2 ) = 4g^2
∫ 1
0
dx
∫ d (^4) q
(2π)^4

N
(q^2 +D)^2
, (51.16)
where nowN= (q+(1−x)k)(q−xk)+m^2. The integral diverges, and so we
analytically continue it tod= 4−εspacetime dimensions. (Here we ignore a
subtlety with the definition ofγ 5 inddimensions, and assume thatγ 52 = 1
andγ 5 pγ/ 5 =−p/continue to hold.) We also make the replacementg→
g ̃με/^2 , where ̃μhas dimensions of mass, so thatgremains dimensionless.
Expanding out the numerator, we have

N=q^2 −x(1−x)k^2 +m^2 + (1− 2 x)kq. (51.17)
The term linear inqintegrates to zero. For the rest, we use the general
result of section 14 to get

̃με
∫
ddq
(2π)d
1
(q^2 +D)^2
=
i
16 π^2
[
2
ε
−ln(D/μ^2 )
]
, (51.18)
̃με
∫ ddq
(2π)d
q^2
(q^2 +D)^2
=
i
16 π^2
[
2
ε
+^12 −ln(D/μ^2 )
]
(− 2 D), (51.19)
whereμ^2 = 4πe−γ ̃μ^2 , and we have dropped terms of orderε. Plugging
eqs. (51.18) and (51.19) into eq. (51.16) yields

ΠΨ loop(k^2 ) =−
g^2
4 π^2
[
1
ε
(k^2 + 2m^2 ) +^16 k^2 +m^2
−
∫ 1
0
dx
(
3 x(1−x)k^2 +m^2
)
ln(D/μ^2 )
]
. (51.20)

We see that the divergent term has (as expected) a form that permits
cancellation by the counterterms.
We evaluated the second diagram of fig. (51.1) in section 31, with the
result

Πφloop(k^2 ) =
λ
(4π)^2
[
1
ε
+^12 −^12 ln(M^2 /μ^2 )
]
M^2. (51.21)
51: Loop Corrections in Yukawa Theory 318

p p p
l
p p+l
Figure 51.2: The one-loop and counterterm corrections to the fermion prop-
agator in Yukawa theory.

The third diagram gives the contribution of the counterterms,

Πct(k^2 ) =−(Zφ−1)k^2 −(ZM−1)M^2. (51.22)
Adding up eqs. (51.20–51.22), we see that finiteness of Π(k^2 ) requires

Zφ= 1−
g^2
4 π^2
(
1
ε
+ finite
)
, (51.23)
ZM = 1 +
(
λ
16 π^2
−
g^2
2 π^2
m^2
M^2
)(
1
ε
+ finite
)
, (51.24)
plus higher-order (ingand/orλ) corrections. Note that, although there is
anO(λ) correction toZM, there is not anO(λ) correction toZφ.
We can impose Π(−M^2 ) = 0 by writing

Π(k^2 ) =
g^2
4 π^2
[∫ 1
0
dx
(
3 x(1−x)k^2 +m^2
)
ln(D/D 0 ) +κφ(k^2 +M^2 )
]
,
(51.25)
whereD 0 =−x(1−x)M^2 +m^2 , andκφis a constant to be determined. We
fixκφby imposing Π′(−M^2 ) = 0, which yields

κφ=
∫ 1
0
dx x(1−x)[3x(1−x)M^2 −m^2 ]/D 0. (51.26)
Note that, in this on-shell renormalization scheme, there is noO(λ) correc-
tion to Π(k^2 ).
Next we turn to the Ψ propagator, which receives the one-loop(and
counterterm) corrections shown in fig. (51.2). The spin indices are con-
tracted in the usual way, following the arrows backwards. Wehave

iΣ1 loop(/p) = (−g)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
[
γ 5 S ̃(/p+ /ℓ)γ 5
]
∆( ̃ ℓ^2 ), (51.27)
whereS ̃(/p) is given by eq. (51.13), and
∆( ̃ ℓ^2 ) =^1
ℓ^2 +M^2 −iǫ

(51.28)
51: Loop Corrections in Yukawa Theory 319

is the free scalar propagator in momentum space.
We evaluate eq. (51.27) with the usual bag of tricks. The result is

iΣ1 loop(/p) =−g^2
∫ 1
0
dx
∫
d^4 q
(2π)^4
N
(q^2 +D)^2
, (51.29)
whereq=ℓ+xpand

N= /q+ (1−x)/p+m , (51.30)
D=x(1−x)p^2 +xm^2 + (1−x)M^2. (51.31)
The integral diverges, and so we analytically continue it tod = 4−ε
spacetime dimensions, make the replacementg→gμ ̃ε/^2 , and take the limit
asε→0. The term linear inqin eq. (51.30) integrates to zero. Using
eq. (51.18), we get

Σ1 loop(/p) =−
g^2
16 π^2
[
1
ε
(/p+ 2m)−
∫ 1
0
dx
(
(1−x)/p+m
)
ln(D/μ^2 )
]
. (51.32)

We see that the divergent term has (as expected) a form that permits
cancellation by the counterterms, which give

Σct(/p) =−(ZΨ−1)/p−(Zm−1)m. (51.33)
Adding up eqs. (51.32) and (51.33), we see that finiteness of Σ(/p) requires

ZΨ= 1−
g^2
16 π^2
(
1
ε
+ finite
)
, (51.34)
Zm= 1−
g^2
8 π^2
(
1
ε
+ finite
)
, (51.35)
plus higher-order corrections.
We can impose Σ(−m) = 0 by writing

Σ(/p) =
g^2
16 π^2
[∫ 1
0
dx
(
(1−x)/p+m
)
ln(D/D 0 ) +κΨ(/p+m)
]
, (51.36)
whereD 0 isDevaluated atp^2 =−m^2 , andκΨis a constant to be deter-
mined. We fixκΨby imposing Σ′(−m) = 0. In differentiating with respect
to /p, we take thep^2 inD, eq. (51.31), to be−p/^2 ; we find

κΨ=− 2
∫ 1
0
dx x^2 (1−x)m^2 /D 0. (51.37)
51: Loop Corrections in Yukawa Theory 320

+l
l
p p+l p
k
p
Figure 51.3: The one-loop correction to the scalar-fermion-fermion vertex
in Yukawa theory.

Next we turn to the correction to the Yukawa vertex. We define the
vertex functioniVY(p′,p) as the sum of one-particle irreducible diagrams
with one incoming fermion with momentump, one outgoing fermion with
momentump′, and one incoming scalar with momentumk=p′−p. The
original vertex−Zggγ 5 is the first term in this sum, and the diagram of
fig. (51.3) is the second. Thus we have

iVY(p′,p) =−Zggγ 5 +iVY,1 loop(p′,p) +O(g^5 ), (51.38)
where

iVY,1 loop(p′,p) = (−g)^3
(
1
i
) 3 ∫ ddℓ
(2π)d
[
γ 5 S ̃(/p′+/ℓ)γ 5 S ̃(/p+/ℓ)γ 5
]
∆( ̃ ℓ^2 ).
(51.39)
The numerator can be written as

N= (/p′+ /ℓ+m)(−/p−/ℓ+m)γ 5 , (51.40)
and the denominators combined in the usual way. We then get

iVY,1 loop(p′,p) =−ig^3
∫
dF 3
∫
d^4 q
(2π)^4
N
(q^2 +D)^3
, (51.41)
where the integral over Feynman parameters was defined in section 16, and
now

q=ℓ+x 1 p+x 2 p′, (51.42)
N= [/q−x 1 p/+ (1−x 2 )/p′+m][−/q−(1−x 1 )/p+x 2 p/′+m]γ 5 , (51.43)
D=x 1 (1−x 1 )p^2 +x 2 (1−x 2 )p′^2 − 2 x 1 x 2 p·p′
+ (x 1 +x 2 )m^2 +x 3 M^2. (51.44)
Using /q/q=−q^2 , we can writeNas

N=q^2 γ 5 +N ̃+ (linear inq), (51.45)
51: Loop Corrections in Yukawa Theory 321

l
k k
k k
1
2 3
4
Figure 51.4: One of six diagrams with a closed fermion loop and four
external scalar lines; the other five are obtained by permuting the external
momenta in all possible inequivalent ways.

where

N ̃= [−x 1 p/+ (1−x 2 )/p′+m][−(1−x 1 )/p+x 2 p/′+m]γ 5. (51.46)
The terms linear inqin eq. (51.45) integrate to zero, and only the first term
is divergent. Performing the usual manipulations, we find

iVY,1 loop(p′,p) =
g^3
8 π^2
[(
1
ε
−^14 −^12
∫
dF 3 ln(D/μ^2 )
)
γ 5 +^14
∫
dF 3
N ̃
D
]
.
(51.47)
From eq. (51.38), we see that finiteness ofVY(p′,p) requires

Zg= 1 +
g^2
8 π^2
(
1
ε
+ finite
)
, (51.48)
plus higher-order corrections.
To fix the finite part ofZg, we need a condition to impose onVY(p′,p).
We will mimic what we did inφ^3 theory in section 16, and requireVY(0,0)
to have the tree-level valueigγ 5. We leave the details to problem 51.2.
Next we turn to the corrections to theφ^4 vertexiV 4 (k 1 ,k 2 ,k 3 ,k 4 ); the
tree-level contribution is−iZλλ. There are diagrams with a closed fermion
loop, as shown in fig. (51.4), plus one-loop diagrams withφparticles only
that we evaluated in section 31. We have

iV 4 ,Ψ loop= (−1)(−g)^4
(
1
i
) 4 ∫ d (^4) ℓ
(2π)^4
Tr
[
S ̃(/ℓ)γ 5 S ̃(/ℓ−k/ 1 )γ 5
×S ̃(/ℓ+/k 2 +/k 3 )γ 5 S ̃(/ℓ+/k 2 )γ 5
]

5 permutations of (k 2 ,k 3 ,k 4 ). (51.49)
Again we can employ the standard methods; there are no unfamiliar as-
pects. This being the case, let us concentrate on obtaining the divergent
51: Loop Corrections in Yukawa Theory 322

part; this will give us enough information to calculate the one-loop contri-
butions to the beta functions forgandλ.
To obtain the divergent part of eq. (51.49), it is sufficient tosetki=

The term in the numerator that contributes to the divergent part is
Tr (/ℓγ 5 )^4 = 4(ℓ^2 )^2 , and the denominator is (ℓ^2 +m^2 )^4. Then we find, after
including identical contributions from the other five permutations of the
external momenta,
V 4 ,Ψ loop=−
3 g^4
π^2
( 1
ε
+ finite
)
. (51.50)

From section 31, we have

V 4 ,φloop=
3 λ
16 π^2
(
1
ε
+ finite
)
. (51.51)

Then, using

V 4 =−Zλλ+V 4 ,Ψ loop+V 4 ,φloop+... , (51.52)
we see that finiteness ofV 4 requires

Zλ= 1 +
(
3 λ
16 π^2
−
3 g^4
π^2 λ
)(
1
ε
+ finite
)
, (51.53)
plus higher-order corrections.

Reference Notes
A detailed derivation of the Lehmann-K ̈all ́en form of the fermion propaga-
tor can be found inItzykson & Zuber.

Problems
51.1) Derive the fermion-loop correction to the scalar propagator by work-
ing through eq. (45.2), and show that it has an extra minus sign rel-
ative to the case of a scalar loop.

51.2) Finish the computation ofVY(p′,p), imposing the condition

VY(0,0) =igγ 5. (51.54)
51.3) Consider makingφa scalar rather than a pseudoscalar, so that the
Yukawa interaction isLYuk=gφΨΨ. In this case, renormalizability
requires us to add a termLφ 3 =^16 Zκκφ^3 , as well as term linear inφto
cancel tadpoles. Find the one-loop contributions to the renormalizing
Zfactors for this theory in theMS scheme.

52: Beta Functions in Yukawa Theory 323

52 Beta Functions in Yukawa Theory (28, 51)
Prerequisite: 28, 51
In this section we will compute the beta functions for the Yukawa coupling
gand theφ^4 couplingλin Yukawa theory, using the methods of section 28.
The relations between the bare and renormalized couplings are

g 0 =Zφ−^1 /^2 ZΨ−^1 Zgμ ̃ε/^2 g , (52.1)
λ 0 =Zφ−^2 Zλμ ̃ελ. (52.2)
Let us define

ln
(
Zφ−^1 /^2 ZΨ−^1 Zg
)
=
∑∞
n=1
Gn(g,λ)
εn
, (52.3)
ln
(
Z−φ^2 Zλ
)
=
∑∞
n=1
Ln(g,λ)
εn
. (52.4)
From our results in section 51, we have

G 1 (g,λ) =
5 g^2
16 π^2
+... , (52.5)
L 1 (g,λ) =
3 λ
16 π^2
+
g^2
2 π^2
−
3 g^4
π^2 λ
+... , (52.6)
where the ellipses stand for higher-order (ing^2 and/orλ) corrections.
Taking the logarithm of eqs. (52.1) and (52.2), and using eqs. (52.3) and
(52.4), we get

lng 0 =
∑∞
n=1
Gn(g,λ)
εn
+ lng+^12 εln ̃μ , (52.7)
lnλ 0 =
∑∞
n=1
Ln(g,λ)
εn
+ lnλ+εln ̃μ. (52.8)
We now use the fact thatg 0 andλ 0 must be independent ofμ. We differen-
tiate eqs. (52.7) and (52.8) with respect to lnμ; the left-hand sides vanish,
and we multiply the right-hand sides bygandλ, respectively. The result
is

0 =
∑∞
n=1
(
g
∂Gn
∂g
dg
dlnμ
+g
∂Gn
∂λ
dλ
dlnμ
)
1
εn
+
dg
dlnμ
+^12 εg , (52.9)
0 =
∑∞
n=1
(
λ
∂Ln
∂g
dg
dlnμ
+λ
∂Ln
∂λ
dλ
dlnμ
)
1
εn
+
dλ
dlnμ
+ελ. (52.10)
52: Beta Functions in Yukawa Theory 324

In a renormalizable theory,dg/dlnμanddλ/dlnμmust be finite in the
ε→0 limit. Thus we can write

dg
dlnμ
=−^12 εg+βg(g,λ), (52.11)
dλ
dlnμ
=−ελ+βλ(g,λ). (52.12)
Substituting these into eqs. (52.9) and (52.10), and matching powers ofε,
we find

βg(g,λ) =g
(
1
2 g
∂
∂g
+λ
∂
∂λ
)
G 1 , (52.13)
βλ(g,λ) =λ
(
1
2 g
∂
∂g
+λ
∂
∂λ
)
L 1. (52.14)
The coefficients of all higher powers of 1/εmust also vanish, but this gives
us no more information about the beta functions.
Using eqs. (52.5) and (52.6) in eqs. (52.13) and (52.14), we get

βg(g,λ) =
5 g^3
16 π^2
+... , (52.15)
βλ(g,λ) =
1
16 π^2
(
3 λ^2 + 8λg^2 − 48 g^4
)
+.... (52.16)
The higher-order corrections have extra factors ofg^2 and/orλ.

Problems
52.1) Compute the one-loop contributions to the anomalous dimensions of
m,M, Ψ, andφ.

52.2) Consider the theory of problem 51.3. Compute the one-loop contri-
butions to the beta functions forg,λ, andκ, and to the anomalous
dimensions ofm,M, Ψ, andφ.

52.3) Consider the beta functions of eqs. (52.15) and (52.16).

a) Let ρ≡λ/g^2 , and computedρ/dlnμ. Express your answer in
terms of gandρ. Explain why it is better to work withgandρ
rather thangandλ. Hint: the answer is mathematical, not physical.
b) Show that there are twofixed points,ρ∗+andρ∗−, wheredρ/dlnμ=
0, and find their values.
c) Suppose that, for some particular value of the renormalization scale
μ, we haveρ= 0 andg≪≪1. What happens toρat much higher
52: Beta Functions in Yukawa Theory 325

values ofμ(but still low enough to keepg ≪1)? At much lower
values ofμ?
d) Same question, but with an initial value ofρ= 5.
e) Same question, but with an initial value ofρ=−5.
f) Find the trajectory in the (ρ,g) plane that is followed for each
of the three starting points asμis varied up and down. Hint: you
should find that the trajectories take the form
g=g 0
∣∣
∣∣
∣
ρ−ρ∗+
ρ−ρ∗−
∣∣
∣∣
∣
ν
for some particular exponentν. Put arrows on the trajectories that
point in the direction of increasingμ.
g) Explain whyρ∗−is called anultraviolet stablefixed point, and why
ρ∗+is called aninfrared stablefixed point.
53: Functional Determinants 326

53 Functional Determinants (44, 45)
Prerequisite: 44, 45
In the section we will explore the meaning of thefunctional determinants
that arise when doing gaussian path integrals, either bosonic or fermionic.
We will be interested in situations where the path integral over one partic-
ular field is gaussian, but generates a functional determinant that depends
on some other field. We will see how to relate this functional determinant
to a certain infinite set of Feynman diagrams. We will need thetechnology
we develop here to compute the path integral for nonabelian gauge theory
in section 70.
We begin by considering a theory of a complex scalar fieldχwith

L=−∂μχ†∂μχ−m^2 χ†χ+gφχ†χ , (53.1)
whereφis a real scalarbackground field. That is,φ(x) is treated as a fixed
function of spacetime. Next we define the path integral

Z(φ) =
∫
Dχ†Dχ ei
∫
d^4 xL, (53.2)
where we use theǫtrick of section 6 to impose vacuum boundary conditions,
and the normalizationZ(0) = 1 is fixed by hand.
Recall from section 44 that if we havencomplex variableszi, then we
can evaluate gaussian integrals by the general formula
∫
dnz dnz ̄exp (−i ̄ziMijzj)∝(detM)−^1. (53.3)

In the case of the functional integral in eq. (53.2), the indexion the inte-
gration variable is replaced by the continuous spacetime labelx, and the
“matrix”Mbecomes

M(x,y) = [−∂x^2 +m^2 −gφ(x)]δ^4 (x−y). (53.4)
In order to apply eq. (53.3), we have to understand what it means to com-
pute the determinant of this expression.
To this end, let us first note that we can writeM=M 0 M ̃, which is
shorthand for
M(x,z) =

∫
d^4 y M 0 (x,y)M ̃(y,z), (53.5)
where

M 0 (x,y) = (−∂x^2 +m^2 )δ^4 (x−y), (53.6)
M ̃(y,z) =δ^4 (y−z)−g∆(y−z)φ(z). (53.7)
53: Functional Determinants 327

Here ∆(y−z) is the Feynman propagator, which obeys

(−∂^2 y+m^2 )∆(y−z) =δ^4 (y−z). (53.8)
After various integrations by parts, it is easy to see that eqs. (53.5–53.7)
reproduce eq. (53.4).
Now we can use the general matrix relation detAB= detAdetB to
conclude that
detM= detM 0 detM. ̃ (53.9)

The advantage of this decomposition is thatM 0 is independent of the
background fieldφ, and so the resulting factor of (detM 0 )−^1 inZ(φ) can
simply be absorbed into the overall normalization. Furthermore, we have
M ̃=I−G, where
I(x,y) =δ^4 (x−y) (53.10)

is the identity matrix, and

G(x,y) =g∆(x−y)φ(y). (53.11)
Thus, forφ(x) = 0, we haveM ̃ =Iand so detM ̃= 1. Then, using
eq. (53.3) and the normalization conditionZ(0) = 1, we see that for nonzero
φ(x) we must have simply

Z(φ) = (detM ̃)−^1. (53.12)
Next, we need the general matrix relation detA= exp Tr lnA, which is
most easily proved by working in a basis whereAis in Jordan form (that
is, all entries below the main diagonal are zero). Thus we canwrite

detM ̃= exp Tr lnM ̃
= exp Tr ln(I−G)
= exp Tr
[
−
∑∞
n=1
1
n
Gn
]
. (53.13)

Combining eqs. (53.12) and (53.13) we get

Z(φ) = exp
∑∞
n=1
1
n
TrGn, (53.14)
where

TrGn=gn
∫
d^4 x 1 ...d^4 xn∆(x 1 −x 2 )φ(x 2 )...∆(xn−x 1 )φ(x 1 ). (53.15)
53: Functional Determinants 328

..

.

Figure 53.1: All connected diagrams withφ(x) treated as an external field.
Each of thendots represents a factor ofigφ(x), and each solid line is aχ
or Ψ propagator.

This is our final result forZ(φ).
To better understand what it means, we will rederive it in a different
way. Consider treating thegφχ†χterm inLas an interaction. This leads
to a vertex that connects twoχpropagators; the associated vertex factor
isigφ(x). According to the general analysis of section 9, we haveZ(φ) =
expiΓ(φ), whereiΓ(φ) is given by a sum of connected diagrams. (We have
called the exponent Γ rather thanWbecause it is naturally interpreted as a
quantum action forφafterχhas been integrated out.) The only connected
diagrams we can draw with these Feynman rules are those of fig.(53.1),
withninsertions of the vertex, wheren≥1. The diagram withnvertices
has ann-fold cyclic symmetry, leading to a symmetry factor ofS=n.
The factor ofiassociated with each vertex is canceled by the factor of 1/i
associated with each propagator. Thus the value of then-vertex diagram
is

1
n
gn
∫
d^4 x 1 ...d^4 xn∆(x 1 −x 2 )φ(x 2 )...∆(xn−x 1 )φ(x 1 ). (53.16)
Summing up these diagrams, and using eq. (53.15), we find

iΓ(φ) =
∑∞
n=1
1
n
TrGn. (53.17)
This neatly reproduces eq. (53.14). Thus we see that a functional determi-
nant can be represented as an infinite sum of Feynman diagrams.
Next we consider a theory of a Dirac fermion Ψ with

L=iΨ/∂Ψ−mΨΨ +gφΨΨ, (53.18)
whereφis again a real scalar background field. We define the path integral

Z(φ) =
∫
DΨDΨei
∫
d^4 xL, (53.19)
53: Functional Determinants 329

where we again use theǫtrick to impose vacuum boundary conditions, and
the normalizationZ(0) = 1 is fixed by hand.
Recall from section 44 that if we havencomplex Grassmann variables
ψi, then we can evaluate gaussian integrals by the general formula
∫
dnψ d ̄ nψexp

(
−iψ ̄iMijψj
)
∝detM. (53.20)
In the case of the functional integral in eq. (53.19), the indexion the
integration variable is replaced by the continuous spacetime labelxplus
the spinor indexα, and the “matrix”Mbecomes

Mαβ(x,y) = [−i/∂x+m−gφ(x)]αβδ^4 (x−y). (53.21)
In order to apply eq. (53.20), we have to understand what it means to
compute the determinant of this expression.
To this end, let us first note that we can writeM=M 0 M ̃, which is
shorthand for

Mαγ(x,z) =
∫
d^4 y M 0 αβ(x,y)M ̃βγ(y,z), (53.22)
where

M 0 αβ(x,y) = (−i/∂x+m)αβδ^4 (x−y), (53.23)
M ̃βγ(y,z) =δβγδ^4 (y−z)−gSβγ(y−z)φ(z). (53.24)
HereSβγ(y−z) is the Feynman propagator, which obeys

(−i/∂y+m)αβSβγ(y−z) =δαγδ^4 (y−z). (53.25)
After various integrations by parts, it is easy to see that eqs. (53.22–53.24)
reproduce eq. (53.21).
Now we can use eq. (53.9). The advantage of this decomposition is that
M 0 is independent of the background fieldφ, and so the resulting factor
of detM 0 inZ(φ) can simply be absorbed into the overall normalization.
Furthermore, we haveM ̃=I−G, where

Iαβ(x,y) =δαβδ^4 (x−y) (53.26)
is the identity matrix, and

Gαβ(x,y) =gSαβ(x−y)φ(y). (53.27)
Thus, forφ(x) = 0, we haveM ̃ =Iand so detM ̃= 1. Then, using
eq. (53.20) and the normalization condition Z(0) = 1, we see that for
nonzeroφ(x) we must have simply

Z(φ) = detM. ̃ (53.28)
53: Functional Determinants 330

Next, we use eqs. (53.13) and (53.28) to get
Z(φ) = exp−
∑∞
n=1
1
n
TrGn, (53.29)
where now

TrGn=gn
∫
d^4 x 1 ...d^4 xntrS(x 1 −x 2 )φ(x 2 )...S(xn−x 1 )φ(x 1 ), (53.30)
and “tr” denotes a trace over spinor indices. This is our finalresult for
Z(φ).
To better understand what it means, we will rederive it in a different
way. Consider treating thegφΨΨ term inLas an interaction. This leads
to a vertex that connects two Ψ propagators; the associated vertex factor
isigφ(x). According to the general analysis of section 9, we haveZ(φ) =
expiΓ(φ), whereiΓ(φ) is given by a sum of connected diagrams. (We have
called the exponent Γ rather thanW because it is naturally interpreted
as a quantum action forφafter Ψ has been integrated out.) The only
connected diagrams we can draw with these Feynman rules are those of
fig. (53.1), withninsertions of the vertex, wheren≥1. The diagram with
nvertices has ann-fold cyclic symmetry, leading to a symmetry factor of
S=n. The factor ofiassociated with each vertex is canceled by the factor
of 1/iassociated with each propagator. The closed fermion loop implies a
trace over the spinor indices. Thus the value of then-vertex diagram is

1
n
gn
∫
d^4 x 1 ...d^4 xntrS(x 1 −x 2 )φ(x 2 )...S(xn−x 1 )φ(x 1 ). (53.31)
Summing up these diagrams, we find that we are missing the overall minus
sign in eq. (53.29). The appropriate conclusion is that we must associate
an extra minus sign with each closed fermion loop.

Part III
Spin One

54: Maxwell’s Equations 332

54 Maxwell’s Equations (3)
Prerequisite: 3
The most common (and important) spin-one particle is the photon. Emis-
sion and absorption of photons by matter is an important phenomenon in
many areas of physics, and so that is the context in which mostphysicists
first encounter a serious treatment of photons. We will use a brief review
of this subject (in this section and the next) as our entry point into the
theory of quantum electrodynamics.
Let us begin with classical electrodynamics. Maxwell’s equations are
∇·E=ρ , (54.1)
∇×B−E ̇ =J, (54.2)

∇×E+B ̇ = 0, (54.3)
∇·B= 0, (54.4)
whereEis the electric field,Bis the magnetic field,ρis the charge density,
andJ is the current density. We have written Maxwell’s equationsin
Heaviside-Lorentz units, and also setc= 1. In these units, the magnitude
of the force between two charges of magnitudeQisQ^2 / 4 πr^2.
Maxwell’s equations must be supplemented by formulae that give us
the dynamics of the charges and currents (such as the Lorentzforce law for
point particles). For now, however, we will treat the charges and currents as
specified sources, and focus on the dynamics of the electromagnetic fields.
The last two of Maxwell’s equations, the ones with no sourceson the
right-hand side, can be solved by writing theEandBfields in terms of a
scalar potentialφand a vector potentialA,

E=−∇φ−A ̇ , (54.5)
B=∇×A. (54.6)
The potentials uniquely determine the fields, but the fields do not uniquely
determine the potentials. Given a particularφandAthat result in a
particularEandB, we will get the sameEandBfrom any other potentials
φ′andA′that are related by

φ′=φ+Γ ̇, (54.7)
A′=A−∇Γ, (54.8)
where Γ is an arbitrary function of spacetime. A change of potentials that
does not change the fields is called agauge transformation. TheEandB
fields aregauge invariant.

54: Maxwell’s Equations 333

All this becomes more compact and elegant in a relativistic notation.
We define the four-vector potential orgauge field

Aμ≡(φ,A). (54.9)
We also define thefield strength

Fμν≡∂μAν−∂νAμ. (54.10)
Obviously,Fμνis antisymmetric:Fμν=−Fνμ. Comparing eqs. (54.5) and
(54.6) with eqs. (54.9) and (54.10), we see that

F^0 i=Ei, (54.11)
Fij=εijkBk. (54.12)
The first two of Maxwell’s equations can now be written as

∂νFμν=Jμ, (54.13)
where
Jμ≡(ρ,J) (54.14)

is the charge-current density four-vector.
If we take the four-divergence of eq. (54.13), we get∂μ∂νFμν=∂μJμ.
The left-hand side of this equation vanishes, because∂μ∂νis symmetric on
exchange ofμandν, whileFμν is antisymmetric. We conclude that we
must have
∂μJμ= 0, (54.15)

or equivalently
ρ ̇+∇·J= 0 ; (54.16)

that is, the electromagnetic current must be conserved.
The last two of Maxwell’s equations can be written as

εμνρσ∂ρFμν= 0, (54.17)
whereεμνρσis the completely antisymmetric Levi-Civita tensor; see section

Plugging in eq. (54.10), we see that eq. (54.17) is automatically satisfied,
since the antisymmetric combination of two derivatives vanishes.
Eqs. (54.7) and (54.8) can be combined into
A′μ=Aμ−∂μΓ. (54.18)
SettingF′μν=∂μA′ν−∂νA′μand using eq. (54.18), we get

F′μν=Fμν−(∂μ∂ν−∂ν∂μ)Γ. (54.19)
54: Maxwell’s Equations 334

The last term vanishes because derivatives commute; thus the field strength
is gauge invariant,
F′μν=Fμν. (54.20)
Next we will find an action that results in Maxwell’s equations as the
equations of motion. We will treat the current as an externalsource. The
action we seek should be Lorentz invariant, gauge invariant, parity and
time-reversal invariant, and no more than second order in derivatives. The
only candidate isS=

∫
d^4 xL, where
L=−^14 FμνFμν+JμAμ. (54.21)
The first term is obviously gauge invariant, becauseFμνis. After a gauge
transformation, eq. (54.18), the second term becomesJμA′μ, and the differ-
ence is

Jμ(A′μ−Aμ) =−Jμ∂μΓ
=−(∂μJμ)Γ−∂μ(JμΓ). (54.22)
The first term in eq. (54.22) vanishes because the current is conserved. The
second term is a total divergence, and its integral overd^4 xvanishes (assum-
ing suitable boundary conditions at infinity). Thus the action specified by
eq. (54.21) is gauge invariant.
SettingFμν=∂μAν−∂νAμand multiplying out the terms, eq. (54.21)
becomes

L=−^12 ∂μAν∂μAν+^12 ∂μAν∂νAμ+JμAμ (54.23)
= +^12 Aμ(gμν∂^2 −∂μ∂ν)Aν+JμAμ−∂μKμ, (54.24)
whereKμ=^12 Aν(∂μAν−∂νAμ). The last term is a total divergence, and can
be dropped. From eq. (54.24), we can see that varyingAμwhile requiring
Sto be unchanged yields the equation of motion

(gμν∂^2 −∂μ∂ν)Aν+Jμ= 0. (54.25)
Noting that∂νFμν=∂ν(∂μAν−∂νAμ) = (∂μ∂ν−gμν∂^2 )Aν, we see that
eq. (54.25) is equivalent to eq. (54.13), and hence to Maxwell’s equations.

55: Electrodynamics in Coulomb Gauge 335

55 Electrodynamics in Coulomb Gauge (54)
Prerequisite: 54
Next we would like to construct the hamiltonian, and quantize the electro-
magnetic field.
There is an immediate difficulty, caused by the gauge invariance: we
have too many degrees of freedom. This problem manifests itself in several
ways. For example, the lagrangian

L=−^14 FμνFμν+JμAμ (55.1)
=−^12 ∂μAν∂μAν+^12 ∂μAν∂νAμ+JμAμ (55.2)
does not contain the time derivative ofA^0. Thus, this field has no canoni-
cally conjugate momentum and no dynamics.
To deal with this problem, we must eliminate the gauge freedom. We
do this by choosing a gauge. We choose a gauge by imposing agauge
condition. This is a condition that we requireAμ(x) to satisfy. The idea
is that there should be only oneAμ(x) that results in a givenFμν(x) and
that also satisfies the gauge condition.
One possible class of gauge conditions isnμAμ(x) = 0, wherenμis a
constant four-vector. Ifnis spacelike (n^2 >0), then we have chosenaxial
gauge; ifnis lightlike, (n^2 = 0), it islightcone gauge; and ifnis timelike,
(n^2 <0), it istemporal gauge.
Another gauge isLorenz gauge, where the condition is∂μAμ= 0. We
will meet a family of closely related gauges in section 62.
In this section, we will work inCoulomb gauge, also known asradiation
gaugeortransverse gauge. The condition for Coulomb gauge is

∇·A(x) = 0. (55.3)
We can impose eq. (55.3) by acting onAi(x) with a projection operator,

Ai(x)→
(
δij−
∇i∇j
∇^2
)
Aj(x). (55.4)
We construct the right-hand side of eq. (55.4) by Fourier-transformingAi(x)
toA ̃i(k), multiplyingA ̃i(k) by the matrixδij−kikj/k^2 , and then Fourier-
transforming back to position space. From now on, whenever we writeAi,
we will implicitly mean the right-hand side of eq. (55.4).
Now let us write out the lagrangian in terms of the scalar and vector
potentials,φ=A^0 andAi, withAiobeying the Coulomb gauge condition.
Starting from eq. (55.2), we get

L=^12 A ̇iA ̇i−^12 ∇jAi∇jAi+JiAi
55: Electrodynamics in Coulomb Gauge 336

+^12 ∇iAj∇jAi+A ̇i∇iφ
+^12 ∇iφ∇iφ−ρφ. (55.5)
In the second line of eq. (55.5), the∇iin each term can be integrated by
parts; in the first term, we will then get a factor of∇j(∇iAi), and in the
second term, we will get a factor of∇iA ̇i. Both of these vanish by virtue
of the gauge condition∇iAi= 0, and so both of these terms can simply be
dropped.
If we now varyφ(and requireS=

∫
d^4 xLto be stationary), we find
thatφobeys Poisson’s equation,

−∇^2 φ=ρ. (55.6)
The solution is

φ(x,t) =
∫
d^3 y
ρ(y,t)
4 π|x−y|
. (55.7)
This solution is unique if we impose the boundary conditionsthatφandρ
both vanish at spatial infinity.
Eq. (55.7) tells us thatφ(x,t) is given entirely in terms of the charge
density at the same time, and so has no dynamics of its own. It is therefore
legitimate to plug eq. (55.7) back into the lagrangian. After an integration
by parts to turn∇iφ∇iφinto−φ∇^2 φ=φρ, the result is

L=^12 A ̇iA ̇i−^12 ∇jAi∇jAi+JiAi+Lcoul, (55.8)
where

Lcoul=−
1
2
∫
d^3 y
ρ(x,t)ρ(y,t)
4 π|x−y|
. (55.9)
We can now varyAi; keeping proper track of the implicit projection opera-
tor in eq. (55.4), we find thatAiobeys the massless Klein-Gordon equation
with the projected current as a source,

−∂^2 Ai(x) =
(
δij−
∇i∇j
∇^2
)
Jj(x). (55.10)
For a free field (Ji= 0), the general solution is

A(x) =
∑
λ=±
∫
dk ̃
[
ε∗λ(k)aλ(k)eikx+ελ(k)a†λ(k)e−ikx
]
, (55.11)
wherek^0 =ω=|k|,dk ̃ =d^3 k/(2π)^32 ω, andε+(k) andε−(k) are po-
larization vectors. In order to satisfy the Coulomb gauge condition, the
polarization vectors must be orthogonal to the wave vectork. We will

55: Electrodynamics in Coulomb Gauge 337

choose them to correspond to right- and left-handed circular polarizations;
fork= (0, 0 ,k), we then have

ε+(k) =√^12 (1,−i,0),
ε−(k) =√^12 (1,+i,0). (55.12)
More generally, the two polarization vectors along with theunit vector in
thekdirection form an orthonormal and complete set,

k·ελ(k) = 0, (55.13)
ελ′(k)·ε∗λ(k) =δλ′λ, (55.14)
∑
λ=±
ε∗iλ(k)εjλ(k) =δij−
kikj
k^2
. (55.15)
The coefficientsaλ(k) anda†λ(k) will become operators after quantization,
which is why we have used the dagger symbol for conjugation.
In complete analogy with the procedure used for a scalar fieldin section
3, we can invert eq. (55.11) and its time derivative to get

aλ(k) = +iελ(k)·
∫
d^3 x e−ikx
↔
∂ 0 A(x), (55.16)
a†λ(k) =−iε∗λ(k)·
∫
d^3 x e+ikx
↔
∂ 0 A(x), (55.17)
wheref

↔
∂μg=f(∂μg)−(∂μf)g.
Now we can proceed to the hamiltonian formalism. First, we compute
the canonically conjugate momentum toAi,

Πi=
∂L
∂A ̇i
=A ̇i. (55.18)
Note that∇iAi= 0 implies∇iΠi= 0. The hamiltonian density is then

H= ΠiA ̇i−L
=^12 ΠiΠi+^12 ∇jAi∇jAi−JiAi+Hcoul, (55.19)
whereHcoul=−Lcoul.
To quantize the field, we impose the canonical commutation relations.
Keeping proper track of the implicit projection operator ineq. (55.4), we
have

[Ai(x,t),Πj(y,t)] =i
(
δij−
∇i∇j
∇^2
)
δ^3 (x−y)
=i
∫
d^3 k
(2π)^3
eik·(x−y)
(
δij−
kikj
k^2
)
. (55.20)

55: Electrodynamics in Coulomb Gauge 338

The commutation relations of theaλ(k) anda†λ(k) operators follow from
eq. (55.20) and [Ai,Aj] = [Πi,Πj] = 0 (at equal times). The result is

[aλ(k),aλ′(k′)] = 0, (55.21)
[a†λ(k),a†λ′(k′)] = 0, (55.22)
[aλ(k),a†λ′(k′)] = (2π)^32 ω δ^3 (k′−k)δλλ′. (55.23)
We interpreta†λ(k) andaλ(k) as creation and annihilation operators for
photons of definite helicity, with helicity +1 corresponding to right-circular
polarization and helicity−1 to left-circular polarization.
It is now straightfoward to write the hamiltonian explicitly in terms of
these operators. We find

H=
∑
λ=±
∫
dk ω a ̃ †λ(k)aλ(k) + 2E 0 V−
∫
d^3 xJ(x)·A(x) +Hcoul, (55.24)
whereE 0 =^12 (2π)−^3

∫
d^3 k ωis the zero-point energy per unit volume that
we found for a real scalar field in section 3,V is the volume of space, the
Coulomb hamiltonian is

Hcoul=
1
2
∫
d^3 xd^3 y
ρ(x,t)ρ(y,t)
4 π|x−y|
, (55.25)
and we use eq. (55.11) to expressAi(x) in terms ofaλ(k) anda†λ(k) at any
one particular time (say,t= 0). This is sufficient, becauseHitself is time
independent.
This form of the hamiltonian of electrodynamics is often used as the
starting point for calculations of atomic transition rates, with the charges
and currents treated via the nonrelativistic Schr ̈odingerequation. The
Coulomb interaction appears explicitly, and theJ·Aterm allows for the
creation and annihilation of photons of definite polarization.

Reference Notes
A more rigorous treatment of quantization in Coulomb gauge can be found
inWeinberg I.

Problems
55.1) Use eqs. (55.13–55.20) and [Ai,Aj] = [Πi,Πj] = 0 (at equal times) to
verify eqs. (55.21–55.23).

55.2) Use eqs. (55.11), (55.14), (55.19), and (55.21–55.23) to verify eq. (55.24).

56: LSZ Reduction for Photons 339

56 LSZ Reduction for Photons (5, 55)
Prerequisite: 5, 55
In section 55, we found that the creation and annihilation operators for free
photons could be written as

a†λ(k) =−iε∗λ(k)·
∫
d^3 x e+ikx
↔
∂ 0 A(x), (56.1)
aλ(k) = +iελ(k)·
∫
d^3 x e−ikx
↔
∂ 0 A(x), (56.2)
whereελ(k) is a polarization vector. From here, we can follow the analysis
of section 5 line by line to deduce the LSZ reduction formula for photons.
The result is that the creation operator for each incoming photon should
be replaced by

a†λ(k)in→iεμλ∗(k)
∫
d^4 x e+ikx(−∂^2 )Aμ(x), (56.3)
and the destruction operator for each outgoing photon should be replaced
by

aλ(k)out→iεμλ(k)
∫
d^4 x e−ikx(−∂^2 )Aμ(x), (56.4)
and then we should take the vacuum expectation value of the time-ordered
product. Note that, in writing eqs. (56.3) and (56.4), we have made them
look nicer by introducingε^0 λ(k)≡0, and then using four-vector dot prod-
ucts rather than three-vector dot products.
The LSZ formula is valid provided the field is normalized according to
the free-field formulae

〈 0 |Ai(x)| 0 〉= 0, (56.5)
〈k,λ|Ai(x)| 0 〉=εiλ(k)eikx, (56.6)
where|k,λ〉is a single photon state, normalized according to

〈k′,λ′|k,λ〉= (2π)^32 ω δ^3 (k′−k)δλλ′. (56.7)
The zero on the right-hand side of eq. (56.5) is required by rotation invari-
ance, and only the overall scale of the right-hand side of eq.(56.6) might
be different in an interacting theory.
The renormalization ofAinecessitates including appropriateZfactors
in the lagrangian,
L=−^14 Z 3 FμνFμν+Z 1 JμAμ. (56.8)

56: LSZ Reduction for Photons 340

HereZ 3 andZ 1 are the traditional names; we will meetZ 2 in section 62.
We must chooseZ 3 so that eq. (56.6) holds. We will fixZ 1 by requiring the
corresponding vertex function to take on a certain value fora particular set
of external momenta.
Next we must compute the correlation functions〈 0 |TAi(x)...| 0 〉. As
usual, we begin by working with free field theory. The analysis is again
almost identical to the case of a scalar field; see problem 8.4. We find that,
in free field theory,

〈 0 |TAi(x)Aj(y)| 0 〉=^1 i∆ij(x−y), (56.9)
where the propagator is

∆ij(x−y) =
∫ d (^4) k
(2π)^4
eik(x−y)
k^2 −iǫ
∑
λ=±ε
i∗
λ(k)ε
j
λ(k). (56.10)
As with a free scalar field, correlations of an odd number of fields van-
ish, and correlations of an even number of fields are given in terms of the
propagator by Wick’s theorem; see section 8.
We would now like to evaluate the path integral for the free electromag-
netic field
Z 0 (J)≡〈 0 | 0 〉J=
∫
DA ei
∫
d^4 x[−^14 FμνFμν+JμAμ]. (56.11)
Here we treat the currentJμ(x) as an external source.
We will evaluateZ 0 (J) in Coulomb gauge. This means that we will
integrate over only those field configurations that satisfy∇·A= 0.
We begin by integrating overA^0. Because the action is quadratic in
Aμ, this is equivalent to solving the variational equation forA^0 , and then
substituting the solution back into the lagrangian. The result is that we
have the Coulomb term in the action,
Scoul=−

1
2
∫
d^4 x d^4 y δ(x^0 −y^0 )
J^0 (x)J^0 (y)
4 π|x−y|
. (56.12)
Since this term does not depend on the vector potential, we simply get a
factor of exp(iScoul) in front of the remaining path integral overAi. We wll
perform this integral formally (as we did for fermion fields in section 43)
by requiring it to yield the correct results for the correlation functions of
Aiwhen we take functional derivatives with respect toJi. In this way we
find that

Z 0 (J) = exp
[
iScoul+
i
2
∫
d^4 xd^4 y Ji(x)∆ij(x−y)Jj(y)
]
. (56.13)

56: LSZ Reduction for Photons 341

We can makeZ 0 (J) look prettier by writing it as

Z 0 (J) = exp
[
i
2
∫
d^4 xd^4 y Jμ(x)∆μν(x−y)Jν(y)
]
, (56.14)
where we have defined

∆μν(x−y)≡
∫ d (^4) k
(2π)^4
eik(x−y)∆ ̃μν(k), (56.15)
∆ ̃μν(k)≡ −^1
k^2
δμ^0 δν^0 +

1
k^2 −iǫ
∑
λ=±ε
μ∗
λ(k)ε
ν
λ(k). (56.16)
The first term on the right-hand side of eq. (56.16) reproduces the Coulomb
term in eq. (56.13) by virtue of the facts that

∫+∞
−∞
dk^0
2 π
e−ik
(^0) (x (^0) −y (^0) )
=δ(x^0 −y^0 ), (56.17)
∫ d (^3) k
(2π)^3
eik·(x−y)
k^2

=
1
4 π|x−y|
. (56.18)
The second term on the right-hand side of eq. (56.16) reproduces the second
term in eq. (56.13) by virtue of the fact thatε^0 λ(k) = 0.
Next we will simplify eq. (56.16). We begin by introducing a unit vector
in the time direction,
ˆtμ= (1, 0 ). (56.19)

Next we need a unit vector in thekdirection, which we will call ˆzμ. We
first note thattˆ·k=−k^0 , and so we can write

(0,k) =kμ+ (ˆt·k)ˆtμ. (56.20)
The square of this four-vector is

k^2 =k^2 + (ˆt·k)^2 , (56.21)
where we have usedˆt^2 =−1. Thus the unit vector that we want is

ˆzμ=
kμ+ (ˆt·k)ˆtμ
[k^2 + (ˆt·k)^2 ]^1 /^2
. (56.22)
Now we recall from section 55 that

∑
λ=±
εiλ∗(k)εjλ(k) =δij−
kikj
k^2
. (56.23)
56: LSZ Reduction for Photons 342

This can be extended toi→μandj→νby writing
∑

λ=±
εμλ∗(k)ενλ(k) =gμν+ˆtμtˆν−zˆμzˆν. (56.24)
It is not hard to check that the right-hand side of eq. (56.24)vanishes if
μ= 0 orν= 0, and agrees with eq. (56.23) forμ=iandν=j. Putting
all this together, we can now write eq. (56.16) as

∆ ̃μν(k) = − ˆt
μˆtν
k^2 + (ˆt·k)^2
+
gμν+ˆtμˆtν−zˆμzˆν
k^2 −iǫ
. (56.25)
The next step is to consider the terms in this expression thatcontain
factors ofkμorkν; from eq. (56.22), we see that these will arise from the
zˆμzˆνterm. In eq. (56.15), a factor ofkμcan be written as a derivative with
respect toxμacting oneik(x−y). This derivative can then be integrated
by parts in eq. (56.14) to give a factor of∂μJμ(x). But∂μJμ(x) vanishes,
because the current must be conserved. Similarly, a factor ofkν can be
turned into∂νJν(y), and also leads to a vanishing contribution. Therefore,
we can ignore any terms in∆ ̃μν(k)that contain factors ofkμorkν.
From eq. (56.22), we see that this means we can make the substitution

zˆμ→
(ˆt·k)ˆtμ
[k^2 + (ˆt·k)^2 ]^1 /^2
. (56.26)
Then eq. (56.25) becomes

∆ ̃μν(k) =^1
k^2 −iǫ
[
gμν+
(
−
k^2
k^2 + (ˆt·k)^2
+ 1−
(ˆt·k)^2
k^2 + (ˆt·k)^2
)
ˆtμˆtν
]
,
(56.27)
where the three coefficients ofˆtμˆtνcome from the Coulomb term, theˆtμˆtν
term in the polarization sum, and the ˆzμzˆν term, respectively. A bit of
algebra now reveals that the net coefficient ofˆtμˆtν vanishes, leaving us
with the elegant expression

∆ ̃μν(k) = g
μν
k^2 −iǫ
. (56.28)
Written in this way, the photon propagator is said to be inFeynman gauge.
(It would still be in Coulomb gauge if we had retained thekμandkνterms
that we previously dropped.)
In the next section, we will rederive eq. (56.28) from a more explicit
path-integral point of view.

Problems
56.1) Use eqs. (55.11) and (55.21–55.23) to verify eqs. (56.9–56.10).

57: The Path Integral for Photons 343

57 The Path Integral for Photons (8, 56)
Prerequisite: 8, 56
In this section, in order to get a better understanding of thephoton path
integral, we will evaluate it directly, using the methods ofsection 8. We
begin with

Z 0 (J) =
∫
DA eiS^0 , (57.1)
S 0 =
∫
d^4 x
[
−^14 FμνFμν+JμAμ
]
. (57.2)

Following section 8, we Fourier-transform to momentum space, where we
find

S 0 =
1
2
∫
d^4 k
(2π)^4
[
−A ̃μ(k)
(
k^2 gμν−kμkν
)
A ̃ν(−k)
+J ̃μ(k)A ̃μ(−k) +J ̃μ(−k)A ̃μ(k)
]
. (57.3)

The next step is to shift the integration variableA ̃so as to “complete the
square”. This involves inverting the 4×4 matrixk^2 gμν−kμkν. However,
this matrix has a zero eigenvalue, and cannot be inverted.
To see this, let us write

k^2 gμν−kμkν=k^2 Pμν(k), (57.4)
where we have defined

Pμν(k)≡gμν−kμkν/k^2. (57.5)
This is a projection matrix because, as is easily checked,

Pμν(k)Pνλ(k) =Pμλ(k). (57.6)
Thus the only allowed eigenvalues ofPare zero and one. There is at least
one zero eigenvalue, because

Pμν(k)kν= 0. (57.7)
On the other hand, the sum of the eigenvalues is given by the trace

gμνPμν(k) = 3. (57.8)
Thus the remaining three eigenvalues must all be one.

57: The Path Integral for Photons 344

Now let us imagine carrying out the path integral of eq. (57.1), with
S 0 given by eq. (57.3). Let us decompose the fieldA ̃μ(k) into components
aligned along a set of linearly independent four-vectors, one of which iskμ.
(It will not matter whether or not this basis set is orthonormal.) Because
the term quadratic inA ̃μinvolves the matrixk^2 Pμν(k), andPμν(k)kν= 0,
the component ofA ̃μ(k) that lies along kμ does not contribute to this
quadratic term. Furthermore, it does not contribute to the linear term
either, because∂μJμ(x) = 0 implieskμJ ̃μ(k) = 0. Thus this component
does not appear in the path integal at all! It then makes no sense to
integrate over it. We therefore define

∫
DAto mean integration over only
those components that are spanned by the remaining three basis vectors,
and therefore satisfykμA ̃μ(k) = 0. This is equivalent to imposing Lorenz
gauge,∂μAμ(x) = 0.
The matrixPμν(k) is simply the matrix that projects a four-vector into
the subspace orthogonal to kμ. Within the subspace, Pμν(k) is equiva-
lent to the identity matrix. Therefore, within the subspace, the inverse
ofk^2 Pμν(k) is (1/k^2 )Pμν(k). Employing theǫtrick to pick out vacuum
boundary conditions replacesk^2 withk^2 −iǫ.
We can now continue following the procedure of section 8, with the
result that

Z 0 (J) = exp
[
i
2
∫
d^4 k
(2π)^4
J ̃μ(k)P
μν(k)
k^2 −iǫ
J ̃ν(−k)
]
= exp
[
i
2
∫
d^4 xd^4 y Jμ(x)∆μν(x−y)Jν(y)
]
, (57.9)
where

∆μν(x−y) =
∫
d^4 k
(2π)^4
eik(x−y)
Pμν(k)
k^2 −iǫ
(57.10)
is the photon propagator inLorenz gauge(also known asLandau gauge).
Of course, because the current is conserved, thekμkνterm inPμν(k) does
not contribute, and so the result is equivalent to that of Feynman gauge,
wherePμν(k) is replaced bygμν.

58: Spinor Electrodynamics 345

58 Spinor Electrodynamics (45, 57)
Prerequisite: 45, 57
In the section, we will studyspinor electrodynamics: the theory of photons
interacting with the electrons and positrons of a Dirac field. (We will
use the termquantum electrodynamicsto denote any theory of photons,
irrespective of the kinds of particles with which they interact.)
We construct spinor electrodynamics by taking the electromagnetic cur-
rentjμ(x) to be proportional to the Noether current corresponding tothe
U(1) symmetry of a Dirac field; see section 36. Specifically,

jμ(x) =eΨ(x)γμΨ(x). (58.1)
Heree =− 0 .302822 is the charge of the electron in Heaviside-Lorentz
units, with ̄h =c= 1. (We will rely on context to distinguish thise
from the base of natural logarithms.) In these units, the fine-structure
constant isα=e^2 / 4 π= 1/ 137 .036. With the normalization of eq. (58.1),
Q=

∫
d^3 xj^0 (x) is the electric charge operator.
Of course, when we specify a number in quantum field theory, wemust
always have a renormalization scheme in mind;e=− 0 .302822 corresponds
to a specific version of on-shell renormalization that we will explore in
sections 62 and 63. The value ofeis different in other renormalization
schemes, such asMS, as we will see in section 66.
The complete lagrangian of our theory is thus

L=−^14 FμνFμν+iΨ/∂Ψ−mΨΨ +eΨγμΨAμ. (58.2)
In this section, we will be concerned with tree-level processes only, and so
we omit renormalizingZfactors.
We have a problem, though. A Noether current is conserved only when
the fields obey the equations of motion, or, equivalently, only at points
in field space where the action is stationary. On the other hand, in our
development of photon path integrals in sections 56 and 57, we assumed
that the current wasalwaysconserved.
This issue is resolved by enlarging the definition of a gauge transfor-
mation to include a transformation on the Dirac field as well as the elec-
tromagnetic field. Specifically, we define a gauge transformation to consist
of

Aμ(x)→Aμ(x)−∂μΓ(x), (58.3)
Ψ(x)→exp[−ieΓ(x)]Ψ(x), (58.4)
Ψ(x)→exp[+ieΓ(x)]Ψ(x). (58.5)
58: Spinor Electrodynamics 346

It is not hard to check thatL(x) isinvariant under this transformation,
whether or not the fields obey their equations of motion. To perform this
check most easily, we first rewriteLas

L=−^14 FμνFμν+iΨ /DΨ−mΨΨ, (58.6)
where we have defined thegauge covariant derivative(or justcovariant
derivativefor short)
Dμ≡∂μ−ieAμ. (58.7)

In the last section, we found thatFμν is invariant under eq. (58.3), and
so the FF term inLis obviously invariant as well. It is also obvious
that themΨΨ term inLis invariant under eqs. (58.4) and (58.5). This
leaves theΨ /DΨ term. This term will also be invariant if, under the gauge
transformation, the covariant derivative of Ψ transforms as

DμΨ(x)→exp[−ieΓ(x)]DμΨ(x). (58.8)
To see if this is true, we note that

DμΨ→
(
∂μ−ie[Aμ−∂μΓ]
)(
exp[−ieΓ]Ψ
)
= exp[−ieΓ]
(
∂μΨ−ie(∂μΓ)Ψ−ie[Aμ−∂μΓ]Ψ
)
= exp[−ieΓ]
(
∂μ−ieAμ
)
Ψ
= exp[−ieΓ]DμΨ. (58.9)
So eq. (58.8) holds, andΨ /DΨ is gauge invariant.
We can also write the transformation rule forDμa little more abstractly
as
Dμ→e−ieΓDμe+ieΓ, (58.10)

where the ordinary derivative inDμ is defined to act on anything to its
right, including any fields that are left unwritten in eq. (58.10). Thus we
have

DμΨ→
(
e−ieΓDμe+ieΓ
)(
e−ieΓΨ
)
=e−ieΓDμΨ, (58.11)
which is, of course, the same as eq. (58.9). We can also express the field
strength in terms of the covariant derivative by noting that

[Dμ,Dν]Ψ(x) =−ieFμν(x)Ψ(x). (58.12)
58: Spinor Electrodynamics 347

We can write this more abstractly as

Fμν=ei[Dμ,Dν], (58.13)
where, again, the ordinary derivative in each covariant derivative acts on
anything to its right. From eqs. (58.10) and (58.13), we see that, under a
gauge transformation,

Fμν→ei
[
e−ieΓDμe+ieΓ,e−ieΓDνe+ieΓ
]
=e−ieΓ
(
i
e[D
μ,Dν]
)
e+ieΓ
=e−ieΓFμνe+ieΓ
=Fμν. (58.14)
In the last line, we are able to cancel thee±ieΓfactors against each other
because no derivatives act on them. Eq. (58.14) shows us that(as we already
knew)Fμνis gauge invariant.
It is interesting to note that the gauge transformation on the fermion
fields, eqs. (58.4–58.5), is a generalization of the U(1) transformation

Ψ→e−iαΨ, (58.15)
Ψ→e+iαΨ, (58.16)
that is a symmetry of the free Dirac lagrangian. The difference is that,
in the gauge transformation, the phase factor is allowed to be a function
of spacetime, rather than a constant that is the same everywhere. Thus,
the gauge transformation is also called alocalU(1) transformation, while
eqs. (58.15–58.16) correspond to aglobalU(1) transformation. We say that,
in a gauge theory, the global U(1) symmetry is promoted to a local U(1)
symmetry, or that we havegauged the U(1) symmetry.
In section 57, we argued that the path integral overAμshould be re-
stricted to those components ofA ̃μ(k) that are orthogonal tokμ, because
the component parallel tokμdid not appear in the integrand. Now we must
make a slightly more subtle argument. We argue that the path integral over
the parallel component is redundant, because the fermionicpath integral
over Ψ andΨ already includes all possible values of Γ(x). Therefore, as in
section 57, we should not integrate over the parallel component. (We will
make a more precise and careful version of this argument whenwe discuss
the quantization of nonabelian gauge theories in section 71.)

58: Spinor Electrodynamics 348

By the standard procedure, this leads us to the following form of the
path integral for spinor electrodynamics:

Z(η,η,J)∝exp
[
ie
∫
d^4 x
(
1
i
δ
δJμ(x)
)(
i
δ
δηα(x)
)
(γμ)αβ
(
1
i
δ
δηβ(x)
)]
×Z 0 (η,η,J), (58.17)
where

Z 0 (η,η,J) = exp
[
i
∫
d^4 xd^4 yη(x)S(x−y)η(y)
]
×exp
[
i
2
∫
d^4 xd^4 y Jμ(x)∆μν(x−y)Jν(y)
]
, (58.18)
and

S(x−y) =
∫ d (^4) p
(2π)^4
(−p/+m)
p^2 +m^2 −iǫ
eip(x−y), (58.19)
∆μν(x−y) =
∫
d^4 k
(2π)^4
gμν
k^2 −iǫ
eik(x−y) (58.20)
are the appropriate Feynman propagators for the corresponding free fields,
with the photon propagator in Feynman gauge. We impose the normaliza-
tionZ(0, 0 ,0) = 1, and write
Z(η,η,J) = exp[iW(η,η,J)]. (58.21)
TheniW(η,η,J) can be expressed as a series of connected Feynman dia-
grams with sources.
The rules for internal and external Dirac fermions were worked out in
the context of Yukawa theory in section 45, and they follow here with no
change. For external photons, the LSZ analysis of section 56implies that
each external photon line carries a factor of the polarization vectorεμ(k).
Putting everything together, we get the following set of Feynman rules
for tree-level processes in spinor electrodynamics.

For eachincoming electron, draw a solid line with an arrow pointed
towardsthe vertex, and label it with the electron’s four-momentum,
pi.
For eachoutgoing electron, draw a solid line with an arrow pointed
awayfrom the vertex, and label it with the electron’s four-momentum,
p′i.
58: Spinor Electrodynamics 349

For eachincoming positron, draw a solid line with an arrow pointed
away from the vertex, and label it withminusthe positron’s four-
momentum,−pi.
For eachoutgoing positron, draw a solid line with an arrow pointed
towardsthe vertex, and label it withminusthe positron’s four-momentum,
−p′i.
For eachincoming photon, draw a wavy line with an arrow pointed
towards the vertex, and label it with the photon’s four-momentum,
ki. (Wavy lines for photons is a standard convention.)
For eachoutgoing photon, draw a wavy line with an arrow pointed
awayfrom the vertex, and label it with the photon’s four-momentum,
k′i.
The only allowed vertex joins two solid lines, one with an arrow point-
ing towards it and one with an arrow pointing away from it, andone
wavy line (whose arrow can point in either direction). Using this
vertex, join up all the external lines, including extra internal lines as
needed. In this way, draw all possible diagrams that aretopologically
inequivalent.
Assign each internal line its own four-momentum. Think ofthe four-
momenta as flowing along the arrows, and conserve four-momentum
at each vertex. For a tree diagram, this fixes the momenta on all the
internal lines.
The value of a diagram consists of the following factors:
for each incoming photon,εμλ∗i(ki);
for each outgoing photon,εμλ′i(k′i);
for each incoming electron,usi(pi);
for each outgoing electron,us′i(p′i);
for each incoming positron,vsi(pi);
for each outgoing positron,vs′i(p′i);
for each vertex,ieγμ;
for each internal photon,−igμν/(k^2 −iǫ);
for each internal fermion,−i(−/p+m)/(p^2 +m^2 −iǫ).
Spinor indices are contracted by starting at one end of a fermion
line: specifically, the end that has the arrow pointing away from the
vertex. The factor associated with the external line is eitheruorv.
58: Spinor Electrodynamics 350

Go along the complete fermion line, following the arrows backwards,
and write down (in order from left to right) the factors associated with
the vertices and propagators that you encounter. The last factor is
either auorv. Repeat this procedure for the other fermion lines, if
any. The vector index on each vertex is contracted with the vector
index on either the photon propagator (if the attached photon line
is internal) or the photon polarization vector (if the attached photon
line is external).
The overall sign of a tree diagram is determined by drawing all con-
tributing diagrams in a standard form: all fermion lines horizontal,
with their arrows pointing from left to right, and with the left end-
points labeled in the same fixed order (from top to bottom); ifthe
ordering of the labels on the right endpoints of the fermion lines in a
given diagram is an even (odd) permutation of an arbitrarilychosen
fixed ordering, then the sign of that diagram is positive (negative).
The value ofiT (at tree level) is given by a sum over the values of all
the contributing diagrams.
In the next section, we will do a sample calculation.

Problems
58.1) ComputeP−^1 Aμ(x,t)P,T−^1 Aμ(x,t)T, andC−^1 Aμ(x,t)C, assuming
thatP,T, andCare symmetries of the lagrangian. (Prerequisite:
40.)

58.2)Furry’s theorem.Show that any scattering amplitude with no exter-
nal fermions, and an odd number of external photons, is zero.

59: Scattering in Spinor Electrodynamics 351

59 Scattering in Spinor Electrodynamics (48, 58)
Prerequisite: 48, 58
In the last section, we wrote down the Feynman rules for spinor electro-
dynamics. In this section, we will compute the scattering amplitude (and
its spin-averaged square) at tree level for the process of electron-positron
annihilation into a pair of photons,e+e−→γγ.
The contributing diagrams are shown in fig. (59.1), and the associated
expression for the scattering amplitude is

T =e^2 εμ 1 ′εν 2 ′v 2
[
γν
(
−p/ 1 + /k′ 1 +m
−t+m^2
)
γμ+γμ
(
−p/ 1 + /k′ 2 +m
−u+m^2
)
γν
]
u 1 ,
(59.1)
whereεμ 1 ′is shorthand forεμλ′ 1 (k′ 1 ),v 2 is shorthand forvs 2 (p 2 ), and so on.
The Mandelstam variables are

s=−(p 1 +p 2 )^2 =−(k′ 1 +k′ 2 )^2 ,
t=−(p 1 −k′ 1 )^2 =−(p 2 −k′ 2 )^2 ,
u=−(p 1 −k′ 2 )^2 =−(p 2 −k′ 1 )^2 , (59.2)
and they obeys+t+u= 2m^2.
Following the procedure of section 46, we write eq. (59.1) as

T =εμ 1 ′εν 2 ′v 2 Aμνu 1 , (59.3)
where

Aμν≡e^2
[
γν
(
−p/ 1 + /k′ 1 +m
−t+m^2
)
γμ+γμ
(
−p/ 1 + /k′ 2 +m
−u+m^2
)
γν
]
. (59.4)

We also have
T∗=T=ερ 1 ∗′εσ 2 ′∗u 1 Aρσv 2. (59.5)

Using/a/b...=.../b/a, we see from eq. (59.4) that

Aρσ=Aσρ. (59.6)
Thus we have

|T|^2 =εμ 1 ′εν 2 ′ερ 1 ∗′εσ 2 ′∗(v 2 Aμνu 1 )(u 1 Aσρv 2 ). (59.7)
Next, we will average over the initial electron and positronspins, using
the technology of section 46; the result is

1
4
∑
s 1 ,s 2
|T|^2 =^14 εμ 1 ′εν 2 ′ερ 1 ∗′εσ 2 ′∗Tr
[
Aμν(−p/ 1 +m)Aσρ(−p/ 2 −m)
]
. (59.8)

59: Scattering in Spinor Electrodynamics 352

2
k 1
k 2
p 1
p 2
p 1 k 1
p 1
p 2
k 2
k 1
p 1 k
Figure 59.1: Diagrams fore+e−→γγ, corresponding to eq. (59.1).
We would also like to sum over the final photon polarizations. From
eq. (59.8), we see that we must evaluate
∑

λ=±
εμλ(k)ερλ∗(k). (59.9)
We did this polarization sum in Coulomb gauge in section 56, with the
result that ∑

λ=±
εμλ(k)ερλ∗(k) =gμρ+ˆtμˆtρ−zˆμzˆρ, (59.10)
whereˆtμis a unit vector in the time direction, and ˆzμis a unit vector in
thekdirection that can be expressed as

ˆzμ=
kμ+ (ˆt·k)ˆtμ
[k^2 + (ˆt·k)^2 ]^1 /^2
. (59.11)
It is tempting to drop thekμandkρterms in eq. (59.10), on the grounds
that the photons couple to a conserved current, and so these terms should
not contribute. (We indeed used this argument to drop the analogous
terms in the photon propagator.) This also follows from the notion that
the scattering amplitude should be invariant under a gauge transformation,
as represented by a transformation of the external polarization vectors of
the form
εμλ(k)→εμλ(k)−iΓ( ̃k)kμ. (59.12)

Thus, if we write a scattering amplitudeT for a process that includes a
particular outgoing photon with four-momentumkμas

T =εμλ(k)Mμ, (59.13)
or a particular incoming photon with four-momentumkμas

T =εμλ∗(k)Mμ, (59.14)
59: Scattering in Spinor Electrodynamics 353

then in either case we should have

kμMμ= 0. (59.15)
Eq. (59.15) is in fact valid; we will give a proof of it, based on the Ward
identity for the electromagnetic current, in section 67. For now, we will
take eq. (59.15) as given, and so drop thekμandkρterms in eq. (59.10).
This leaves us with
∑

λ=±
εμλ(k)ερλ∗(k)→gμρ+ˆtμˆtρ−
(ˆt·k)^2
k^2 + (ˆt·k)^2
tˆμˆtρ. (59.16)
But, for an external photon,k^2 = 0. Thus the second and third terms in
eq. (59.16) cancel, leaving us with the beautifully simple substitution rule
∑

λ=±
εμλ(k)ερλ∗(k)→gμρ. (59.17)
Using eq. (59.17), we can sum|T|^2 over the polarizations of the outgoing
photons, in addition to averaging over the spins of the incoming fermions;
the result is

〈|T|^2 〉 ≡^14
∑
λ′ 1 ,λ′ 2
∑
s 1 ,s 2
|T|^2
=^14 Tr
[
Aμν(−p/ 1 +m)Aνμ(−p/ 2 −m)
]
=e^4
[
〈Φtt〉
(m^2 −t)^2
+
〈Φtu〉+〈Φut〉
(m^2 −t)(m^2 −u)
+
〈Φuu〉
(m^2 −u)^2
]
, (59.18)
where

〈Φtt〉=^14 Tr
[
γν(−p/ 1 +/k′ 1 +m)γμ(−p/ 1 +m)γμ(−p/ 1 +/k′ 1 +m)γν(−p/ 2 −m)
]
,
〈Φuu〉=^14 Tr
[
γμ(−p/ 1 +/k′ 2 +m)γν(−p/ 1 +m)γν(−p/ 1 +/k′ 2 +m)γμ(−p/ 2 −m)
]
,
〈Φtu〉=^14 Tr
[
γν(−p/ 1 +/k′ 1 +m)γμ(−p/ 1 +m)γν(−p/ 1 +/k′ 2 +m)γμ(−p/ 2 −m)
]
,
〈Φut〉=^14 Tr
[
γμ(−p/ 1 +/k′ 2 +m)γν(−p/ 1 +m)γμ(−p/ 1 +/k′ 1 +m)γν(−p/ 2 −m)
]
.
(59.19)
Examinging〈Φtt〉and〈Φuu〉, we see that they are transformed into each
other byk′ 1 ↔k 2 ′, which is equivalent tot↔u. The same is true of〈Φtu〉
and〈Φut〉. Thus we need only compute〈Φtt〉and〈Φtu〉, and then take
t↔uto get〈Φuu〉and〈Φut〉.

59: Scattering in Spinor Electrodynamics 354

Now we can apply the gamma-matrix technology of section 47. In
particular, we will need thed= 4 relations

γμγμ=− 4 ,
γμ/aγμ= 2/a ,
γμ/a/bγμ= 4(ab),
γμ/a/b/cγμ= 2/c/b/a , (59.20)
in addition to the trace formulae. We also need

p 1 p 2 =−^12 (s− 2 m^2 ),
k′ 1 k 2 ′ =−^12 s ,
p 1 k′ 1 =p 2 k 2 ′ = +^12 (t−m^2 ),
p 1 k′ 2 =p 2 k 1 ′ = +^12 (u−m^2 ). (59.21)
which follow from eq. (59.2) plus the mass-shell conditionsp^21 =p^22 =−m^2
andk′ 12 =k 2 ′^2 = 0. After a lengthy and tedious calculation, we find

〈Φtt〉= 2[tu−m^2 (3t+u)−m^4 ], (59.22)
〈Φtu〉= 2m^2 (s− 4 m^2 ), (59.23)
which then implies

〈Φuu〉= 2[tu−m^2 (3u+t)−m^4 ], (59.24)
〈Φut〉= 2m^2 (s− 4 m^2 ). (59.25)
This completes our calculation.
Other tree-level scattering processes in spinor electrodynamics pose no
new calculational difficulties, and are left to the problems.
In the high-energy limit, where the electron can be treated as massless,
we can reduce our labor with the method ofspinor helicity, which was
introduced in section 50. We take this up in the next section.

Problems
59.1) Compute〈|T|^2 〉forCompton scattering,e−γ→e−γ. You should
find that your result is the same as that fore+e−→γγ, but with
s↔t, and an extra overall minus sign. This is an example ofcrossing
symmetry; there is an overall minus sign for each fermion that is
moved from the initial to the final state.

59: Scattering in Spinor Electrodynamics 355

59.2) Compute〈|T|^2 〉forBhabha scattering,e+e−→e+e−.

59.3) Compute〈|T|^2 〉forMøller scattering,e−e−→e−e−. You should
find that your result is the same as that fore+e−→e+e−, but with
s↔u. This is another example of crossing symmetry.

60: Spinor Helicity for Spinor Electrodynamics 356

60 Spinor Helicity for Spinor Electrodynamics (50, 59)
Electrodynamics
Prerequisite: 50, 59
In section 50, we introduced a special notation foruandvspinors of definite
helicity formasslesselectrons and positrons. This notation greatly simpli-
fies calculations in the high-energy limit (s,|t|, and|u|all much greater
thanm^2 ).
We define thetwistors
|p]≡u−(p) =v+(p),
|p〉 ≡u+(p) =v−(p),
[p| ≡u+(p) =v−(p),

〈p| ≡u−(p) =v+(p). (60.1)
We then have

[k||p] = [k p],
〈k||p〉=〈k p〉,
[k||p〉= 0,
〈k||p] = 0, (60.2)
where thetwistor products[kp] and〈k p〉are antisymmetric,

[kp] =−[pk],
〈k p〉=−〈pk〉, (60.3)
and related by complex conjugation,〈pk〉∗= [kp]. They can be expressed
explicitly in terms of the components of the massless four-momentakand
p. However, more useful are the relations

〈k p〉[pk] = Tr^12 (1−γ 5 )/kp/
=− 2 k·p
=−(k+p)^2 (60.4)
and

〈pq〉[q r]〈r s〉[sp] = Tr^12 (1−γ 5 )/p/q/r/s
= 2[(p·q)(r·s)−(p·r)(q·s) + (p·s)(q·r)
+iεμνρσpμqνrρsσ]. (60.5)
60: Spinor Helicity for Spinor Electrodynamics 357

Finally, for any massless four-momentumpwe can write

−p/=|p〉[p|+|p]〈p|. (60.6)
We will quote other results from section 50 as we need them.
To apply this formalism to spinor electrodynamics, we need to write
photon polarization vectors in terms of twistors. The formulae we need are

εμ+(k) =−
〈q|γμ|k]
√
2 〈q k〉
, (60.7)
εμ−(k) =−
[√q|γμ|k〉
2 [q k]
, (60.8)
whereqis an arbitrary masslessreference momentum.
We will verify eqs. (60.7) and (60.8) for a specific choice ofk, and then
rely on the Lorentz transformation properties of twistors to conclude that
the result must hold in any frame (and therefore for any massless four-
momentumk).
We will choosekμ = (ω,ωˆz) =ω(1, 0 , 0 ,1). Then, the most general
form ofεμ+(k) is

εμ+(k) =eiφ√^12 (0, 1 ,−i,0) +Ckμ. (60.9)
Hereeiφis an arbitrary phase factor, andCis an arbitrary complex num-
ber; the freedom to add a multiple ofkcomes from the underlying gauge
invariance.
To verify that eq. (60.7) reproduces eq. (60.9), we need the explicit form
of the twistors|k] and|k〉when the three-momentum is in thezdirection.
Using results in section 50 we find

|k] =
√
2 ω



0
1
0
0


, |k〉=
√
2 ω



0
0
1
0


. (60.10)
For any value ofq, the twistor〈q|takes the form

〈q|= (0, 0 , α, β), (60.11)
whereαandβare complex numbers. Plugging eqs. (60.10) and (60.11) into
eq. (60.7), and using

γμ=
(
0 σμ
̄σμ 0
)
(60.12)
60: Spinor Helicity for Spinor Electrodynamics 358

along with σμ = (I,~σ) and ̄σμ = (I,−~σ), we find that we reproduce
eq. (60.9) witheiφ= 1 andC=−β/(

√
2 αω). There is now no need to check
eq. (60.8), becauseεμ−(k) =−[εμ+(k)]∗, as can be seen by using〈q k〉∗ =
−[q k] along with another result from section 50,〈q|γμ|k]∗=〈k|γμ|q].
In spinor electodynamics, the vector index on a photon polarization
vector is always contracted with the vector index on a gamma matrix. We
can get a convenient formula for /ε±(k) by using the Fierz identities

−^12 γμ〈q|γμ|k] =|k]〈q|+|q〉[k|, (60.13)
−^12 γμ[q|γμ|k〉=|k〉[q|+|q]〈k|. (60.14)
We then have

/ε+(k;q) =
√
2
〈q k〉
(
|k]〈q|+|q〉[k|
)
, (60.15)
/ε−(k;q) =
√
2
[q k]
(
|k〉[q|+|q]〈k|
)
, (60.16)
where we have added the reference momentum as an explicit argument on
the left-hand sides.
Now we have all the tools we need for doing calculations. However,
we can simplify things even further by making maximal use of crossing
symmetry.
Note from eq. (60.1) thatu−(which is the factor associated with an in-
coming electron) andv+(an outgoing positron) are both represented by the
twistor|p], whileu+(an outgoing electron) andv−(an incoming positron)
are both represented by [p|. Thus the square-bracket twistors correspond
to outgoing fermions with positive helicity, and incoming fermions with
negative helicity. Similarly, the angle-bracket twistorscorrespond to out-
going fermions with negative helicity, and incoming fermions with positive
helicity.
Let us adopt a convention in which all particles are assigned four-
momenta that are treated as outgoing. A particle that has an assigned four-
momentumpthen has physical four-momentumǫpp, whereǫp= sign(p^0 ) =
+1 if the particle is physically outgoing, andǫp = sign(p^0 ) =−1 if the
particle is physically incoming.
Since the physical three-momentum of an incoming particle is opposite
to its assigned three-momentum, a particle with negative helicity relative
to its physical three-momentum has positive helicity relative to its assigned
three-momentum. From now on, we will refer to the helicity ofa particle
relative to its assigned momentum. Thus a particle that we say has “pos-
itive helicity” actually has negative physical helicity ifit is incoming, and
positive physical helicity if it is outgoing.

60: Spinor Helicity for Spinor Electrodynamics 359

4
p 1
p 2
p 1
p 2
p 4
p 4 p 3
p 1 p 3
p 3
p 1 p
Figure 60.1: Diagrams for fermion-fermion scattering, with all momenta
treated as outgoing.

With this convention, the square-bracket twistors|p] and [p|represent
positive-helicity fermions, and the angle-bracket twistors|p〉and〈p|repre-
sent negative-helicity fermions. Whenǫp= sign(p^0 ) =−1, we analytically
continue the twistors by replacing eachω^1 /^2 in eq. (60.10) withi|ω|^1 /^2. Then
all of our formulae for twistors and polarizations hold without change, with
the exception of the rule for complex conjugation of a twistor product,
which becomes
〈pk〉∗=ǫpǫk[kp]. (60.17)
Now we are ready to calculate some amplitudes. Consider firstthe
process of fermion-fermion scattering. The contributing tree-level diagrams
are shown in fig. (60.1).
The first thing to notice is that a diagram is zero if two external fermion
lines that meet at a vertex have the same helicity. This is because (as shown
in section 50) we get zero if we sandwich the product of an odd number of
gamma matrices between two twistors of the same helicity. Inparticular,
we have〈p|γμ|k〉= 0 and [p|γμ|k] = 0. Thus, we will get a nonzero result
for the tree-level amplitude only if two of the helicities are positive, and
two are negative. This means that, of the 2^4 = 16 possible combinations
of helicities, only six give a nonzero tree-level amplitude: T++−−,T+−+−,
T+−−+,T−−++,T−+−+, andT−++−, where the notation isTs 1 s 2 s 3 s 4. Fur-
thermore, the last three of these are related to the first three by complex
conjugation, so we only have three amplitudes to compute.
Let us begin withT+−−+. Only the first diagram of fig. (60.1) con-
tributes, because the second has two postive-helicity lines meeting at a
vertex. To evaluate the first diagram, we note that the two vertices con-
tribute a factor of (ie)^2 =−e^2 , and the internal photon line contributes a
factor ofigμν/s 13 , where we have defined the Mandelstam variable

sij≡−(pi+pj)^2. (60.18)
Following the charge arrows backwards on each fermion line,and dividing

60: Spinor Helicity for Spinor Electrodynamics 360

byito getT (rather thaniT), we find

T+−−+=−e^2 〈 3 |γμ|1] [4|γμ| 2 〉/s 13
= +2e^2 [1 4]〈2 3〉/s 13 , (60.19)
where〈 3 |is short for〈p 3 |, etc, and we have used yet another form of the
Fierz identity to get the second line.
The computation ofT+−+−is exactly analogous, except that now it is
only the second diagram of fig. (60.1) that contributes. According to the
Feynman rules, this diagram comes with a relative minus sign, and so we
have
T+−+−=− 2 e^2 [1 3]〈2 4〉/s 14. (60.20)
Finally, we turn toT++−−. Now both diagrams contribute, and we have

T++−−=−e^2
(
〈 3 |γμ|1]〈 4 |γμ|2]
s 13
−
〈 4 |γμ|1]〈 3 |γμ|2]
s 14
)
=− 2 e^2 [1 2]〈3 4〉
(
1
s 13
+
1
s 14
)
= +2e^2 [1 2]〈3 4〉
( s
12
s 13 s 14
)
, (60.21)
where we used the Mandelstam relations 12 +s 13 +s 14 = 0 to get the last
line.
To get the cross section for a particular set of helicities, we must take the
absolute squares of the amplitudes. These follow from eqs. (60.4), (60.17),
and (60.18) :
|〈1 2〉|^2 =|[1 2]|^2 =ǫ 1 ǫ 2 s 12 =|s 12 |. (60.22)

We can then compute the spin-averaged cross section by summing the ab-
solute squares of eqs. (60.19–60.21), multiplying by two toaccount for the
processes in which all helicities are opposite (and which have amplitudes
that are related by complex conjugation), and then dividingby four to aver-
age over the initial helicities. Making use ofs 34 =s 12 and its permutations,
we find

〈|T|^2 〉= 2e^4
(
s^214
s^213
+
s^213
s^214
+
s^412
s^213 s^214
)
= 2e^4
(
s^412 +s^413 +s^414
s^213 s^214
)
. (60.23)

For the processes ofe−e−→e−e−ande+e+→e+e+, we haves 12 =s,
s 13 =t, ands 14 =u; fore+e−→e+e−, we haves 13 =s,s 14 =t, and
s 12 =u.

60: Spinor Helicity for Spinor Electrodynamics 361

4
k 3

p 2 k 4 p 2 k

p 1 p 1

p 1 p 1

k 4

3
k 3 k

Figure 60.2: Diagrams for fermion-photon scattering, withall momenta
treated as outgoing.

Now we turn to processes with two external fermions and two external
photons, as shown in fig. (60.2). The first thing to notice is that a diagram is
zero if the two external fermion lines have the same helicity. This is because
the corresponding twistors sandwich an odd number of gamma matrices:
one from each vertex, and one from the massless fermion propagatorS ̃(p) =
−/p/p^2. Thus we need only computeT+−λ 3 λ 4 sinceT−+λ 3 λ 4 is related by
complex conjugation.
Next we use eqs. (60.15–60.16) and (60.2–60.3) to get

/ε−(k;p)|p] = 0, (60.24)
[p|/ε−(k;p) = 0. (60.25)
/ε+(k;p)|p〉= 0, (60.26)
〈p|/ε+(k;p) = 0, (60.27)
Thus we can get some amplitudes to vanish with appropriate choices of the
reference momenta in the photon polarizations.
So, let us consider

T+−λ 3 λ 4 =−e^2 〈 2 |/ελ 4 (k 4 ;q 4 )(/p 1 + /k 3 )/ελ 3 (k 3 ;q 3 )|1]/s 13
−e^2 〈 2 |/ελ 3 (k 3 ;q 3 )(/p 1 + /k 4 )/ελ 4 (k 4 ;q 4 )|1]/s 14. (60.28)
If we takeλ 3 =λ 4 =−, then we can get both terms in eq. (60.28) to vanish
by choosingq 3 =q 4 =p 1 , and using eq. (60.24). If we takeλ 3 =λ 4 = +,
then we can get both terms in eq. (60.28) to vanish by choosingq 3 =q 4 =p 2 ,
and using eq. (60.27).
Thus, we need only computeT+−−+andT+−+−. ForT+−+−, we can
get the second term in eq. (60.28) to vanish by choosingq 3 =p 2 , and using
eq. (60.27). Then we have

T+−+−=−e^2 〈 2 |/ε−(k 4 ;q 4 )(/p 1 + /k 3 )/ε+(k 3 ;p 2 )|1]/s 13
60: Spinor Helicity for Spinor Electrodynamics 362

=−e^2
√
2
[q 4 4]
〈2 4〉[q 4 |(/p 1 + /k 3 )| 2 〉[3 1]
√
2
〈2 3〉
1
s 13
. (60.29)
Next we note that [p|p/= 0, and so it is useful to choose eitherq 4 =p 1
orq 4 =k 3. There is no obvious advantage in one choice over the other,
and they must give equivalent results, so let us takeq 4 =k 3. Then, using
eq. (60.6) for /k 3 , we get

T+−+−= 2e^2
〈2 4〉[3 1]〈1 2〉[3 1]
[3 4]〈2 3〉s 13
(60.30)
Now we use [3 1]〈1 2〉=−[3 4]〈4 2〉in the numerator (see problem 60.2),
and sets 13 =〈1 3〉[3 1] in the denominator. Canceling common factors and
using antisymmetry of the twistor product then yields

T+−+−= 2e^2
〈2 4〉^2
〈1 3〉〈2 3〉
. (60.31)
We can now getT+−−+simply by exchanging the labels 3 and 4,

T+−−+= 2e^2
〈2 3〉^2
〈1 4〉〈2 4〉
. (60.32)
We can compute the spin-averaged cross section by summing the abso-
lute squares of eqs. (60.31) and (60.32), multiplying by twoto account for
the processes in which all helicities are opposite (and which have ampli-
tudes that are related by complex conjugation), and then dividing by four
to average over the initial helicities. The result is

〈|T|^2 〉= 2e^4
(∣∣
∣∣s^13
s 14
∣∣
∣∣+
∣∣
∣∣s^14
s 13
∣∣
∣∣
)
. (60.33)

For the processes ofe−γ→e−γande+γ→e+γ, we haves 13 =s,s 12 =t,
ands 14 =u; fore+e−→γγandγγ→e+e−we haves 12 =s,s 13 =t, and
s 14 =u.

Problems
60.1) a) Show that

p·ε+(k;q) =
〈q p〉[pk]
√
2 〈q k〉
, (60.34)
p·ε−(k;q) =
[q p]〈pk〉
√
2 [q k]
. (60.35)
60: Spinor Helicity for Spinor Electrodynamics 363

Use this result to show that
k·ε±(k;q) = 0, (60.36)
which is required by gauge invariance, and also that
q·ε±(k;q) = 0. (60.37)
b) Show that
ε+(k;q)·ε+(k′;q′) =
〈q q′〉[k k′]
〈q k〉〈q′k′〉
, (60.38)
ε−(k;q)·ε−(k′;q′) =
[q q′]〈k k′〉
[q k] [q′k′]
, (60.39)
ε+(k;q)·ε−(k′;q′) =
〈q k′〉[k q′]
〈q k〉[q′k′]
. (60.40)
Note that the right-hand sides of eqs. (60.38) and (60.39) vanish if
q′=q, and that the right-hand side of eq. (60.40) vanishes ifq=k′
orq′=k.
60.2) a) For a process withnexternal particles, and all momenta treated
as outgoing, show that
∑n

j=1
〈ij〉[j k] = 0 and
∑n
j=1
[ij]〈j k〉= 0. (60.41)
Hint: make use of eq. (60.6).
b) Forn= 4, show that [3 1]〈1 2〉=−[3 4]〈4 2〉.
60.3) Use various identities to show that eq. (60.31) can also be written as

T+−+−=− 2 e^2
[1 3]^2
[1 4] [2 4]
. (60.42)
60.4) a) Show explicitly that you would get the same result aseq. (60.31)
if you setq 4 =p 1 in eq. (60.29).
b) Show explicitly that you would get the same result as eq. (60.31)
if you setq 4 =p 2 in eq. (60.29).

61: Scalar Electrodynamics 364

61 Scalar Electrodynamics (58)
Prerequisite: 58
In this section, we will consider how charged spin-zero particles interact
with photons. We begin with the lagrangian for a complex scalar field with
a quartic interaction,

L=−∂μφ†∂μφ−m^2 φ†φ−^14 λ(φ†φ)^2. (61.1)
This lagrangian is obviously invariant under the global U(1) symmetry

φ(x)→e−iαφ(x),
φ†(x)→e+iαφ†(x). (61.2)
We would like to promote this global symmetry to a local symmetry,

φ(x)→exp[−ieΓ(x)]φ(x), (61.3)
φ†(x)→exp[+ieΓ(x)]φ†(x). (61.4)
To do so, we must replace each ordinary derivative in eq. (61.1) with a
covariant derivative
Dμ≡∂μ−ieAμ, (61.5)

whereAμtransforms as

Aμ(x)→Aμ(x)−∂μΓ(x), (61.6)
which implies thatDμtransforms as

Dμ→exp[−ieΓ(x)]Dμexp[+ieΓ(x)]. (61.7)
Our complete lagrangian forscalar electrodynamicsis then

L=−(Dμφ)†Dμφ−m^2 φ†φ−^14 λ(φ†φ)^2 −^14 FμνFμν. (61.8)
We have added the usual gauge-invariant kinetic term for thegauge field.
The quartic interaction term has a dimensionless coefficient, and so is nec-
essary for renormalizability. For now, we omit the renormalizingZfactors.
Of course, eq. (61.8) is invariant under a global U(1) transformation as
well as a local U(1) transformation: we simply set Γ(x) to a constant. Then
we can find the conserved Noether current corresponding to this symmetry,
following the procedure of section 22. In the case of spinor electrodynamics,
this current is same as it is for a free Dirac field,jμ=ΨγμΨ. In the case
of a complex scalar field, we find

jμ=−i[φ†Dμφ−(Dμφ)†φ]. (61.9)
61: Scalar Electrodynamics 365

k k
Figure 61.1: The three vertices of scalar electrodynamics;the corresponding
vertex factors areie(k+k′)μ,− 2 ie^2 gμν, and−iλ.

With a factor ofe, this current should be identified as the electromag-
netic current. Because the covariant derivative appears ineq. (61.9), the
electromagnetic current depends explicitly on the gauge field. We had not
previously contemplated this possibility, but in scalar electrodynamics it
arises naturally, and is essential for gauge invariance.
It also poses no special problem in the quantum theory. We will make
the same assumption that we did for spinor electrodynamics:namely, that
the correct procedure is to omit integration over the component ofA ̃μ(k)
that is parallel tokμ, on the grounds that this integration is redundant.
This leads to the same Feynman rules for internal and external photons
as in section 58. The Feyman rules for internal and external scalars are
the same as those of problem 10.2. We will call the spin-zero particle with
electric charge +eascalar electronorselectron(recall that our convention
is thateis negative), and the spin-zero particle with electric charge−e
ascalar positron orspositron. Scalar lines (traditionally drawn as dashed
in scalar electrodynamics) carry a charge arrow whose direction must be
preserved when lines are joined by vertices.
To determine the kinds of vertices we have, we first write out the inter-
action terms in the lagrangian of eq. (61.8):

L 1 =ieAμ[(∂μφ†)φ−φ†∂μφ]−e^2 AμAμφ†φ−^14 λ(φ†φ)^2. (61.10)
This leads to the vertices shown in fig. (61.1). The vertex factors associated
with the last two terms are− 2 ie^2 gμν and−iλ. To get the vertex factor
for the first term, we note that if|k〉is an incoming selectron state, then
〈 0 |φ(x)|k〉=eikxand〈 0 |φ†(x)|k〉= 0; and if〈k′|is an outgoing selectron
state, then〈k′|φ†(x)| 0 〉=e−ik
′x
and〈 0 |φ(x)|k〉= 0. Therefore, in free field
theory,

〈k′|(∂μφ†)φ|k〉=−ik′μe−i(k
′−k)x
, (61.11)
〈k′|φ†∂μφ|k〉= +ikμe−i(k
′−k)x
. (61.12)

61: Scalar Electrodynamics 366

This implies that the vertex factor for the first term in eq. (61.10) is given
byi(ie)[(−ik′μ)−(ikμ)] =ie(k+k′)μ.
Putting everything together, we get the following set of Feynman rules
for tree-level processes in scalar electrodynamics.

For eachincoming selectron, draw a dashed line with an arrow pointed
towardsthe vertex, and label it with the selectron’s four-momentum,
ki.
For eachoutgoing selectron, draw a dashed line with an arrow pointed
awayfrom the vertex, and label it with the selectron’s four-momentum,
k′i.
For eachincoming spositron, draw a dashed line with an arrow pointed
awayfrom the vertex, and label it withminusthe spositron’s four-
momentum,−ki.
For eachoutgoing spositron, draw a dashed line with an arrow pointed
towards the vertex, and label it withminusthe spositron’s four-
momentum,−k′i.
For eachincoming photon, draw a wavy line with an arrow pointed
towards the vertex, and label it with the photon’s four-momentum,
ki.
For eachoutgoing photon, draw a wavy line with an arrow pointed
awayfrom the vertex, and label it with the photon’s four-momentum,
k′i.
There are three allowed vertices, shown in fig. (61.1). Using these
vertices, join up all the external lines, including extra internal lines as
needed. In this way, draw all possible diagrams that aretopologically
inequivalent.
Assign each internal line its own four-momentum. Think ofthe four-
momenta as flowing along the arrows, and conserve four-momentum
at each vertex. For a tree diagram, this fixes the momenta on all the
internal lines.
The value of a diagram consists of the following factors:
for each incoming photon,εμλ∗i(ki);
for each outgoing photon,εμλi(ki);
for each incoming or outgoing selectron or spositron, 1;
for each scalar-scalar-photon vertex,ie(k+k′)μ;
61: Scalar Electrodynamics 367

2
k 2 k 2
k 1 k (^1) k 1
k 2
k
k
1
2
1 k 1 k
k
k k
1
k 2
1
k 2
k 2
Figure 61.2: Diagrams fore ̃+ ̃e−→γγ.
for each scalar-scalar-photon-photon vertex,− 2 ie^2 gμν;
for each four-scalar vertex,−iλ;
for each internal photon,−igμν/(k^2 −iǫ);
for each internal scalar,−i/(k^2 +m^2 −iǫ).

The vector index on each vertex is contracted with the vector index
on either the photon propagator (if the attached photon lineis inter-
nal) or the photon polarization vector (if the attached photon line is
external).
The value ofiT (at tree level) is given by a sum over the values of all
the contributing diagrams.
Let us compute the scattering amplitude for a particular process, ̃e+ ̃e−→
γγ, wheree ̃−denotes a selectron. We have the diagrams of fig. (61.2). The
amplitude is

iT = (ie)^2
1
i
(2k 1 −k′ 1 )μεμ 1 ′(k 1 −k′ 1 −k 2 )νεν 2 ′
m^2 −t
+ (1′↔ 2 ′)
− 2 ie^2 gμνεμ 1 ′εν 2 ′, (61.13)
wheret =−(k 1 −k′ 1 )^2 andu =−(k 1 −k′ 2 )^2. This expression can be
simplified by noting thatk 1 −k 1 ′−k 2 =k′ 2 − 2 k 2 , and thatk′i·ε′i= 0. Then
we have

T =−e^2
[
4(k 1 ·ε 1 ′)(k 2 ·ε 2 ′)
m^2 −t
+
4(k 1 ·ε 2 ′)(k 2 ·ε 1 ′)
m^2 −u
+ 2(ε 1 ′·ε 2 ′)
]
. (61.14)

To get the polarization-summed cross section, we take the absolute square
of eq. (61.14), and use the substitution rule
∑

λ=±
εμλ(k)ερλ∗(k)→gμρ. (61.15)
This is a straightforward calculation, which we leave to theproblems.

61: Scalar Electrodynamics 368

Problems
61.1) Compute〈|T|^2 〉for ̃e+ ̃e−→γγ, and express your answer in terms of
the Mandelstam variables.

61.2) Compute〈|T|^2 〉for the process ̃e−γ→e ̃−γ. You should find that
your result is the same as that for ̃e+e ̃−→γγ, but withs↔t, an
example of crossing symmetry.

62: Loop Corrections in Spinor Electrodynamics 369

62 Loop Corrections in Spinor Electrodynamics (51, 59)
Electrodynamics
Prerequisite: 51, 59
In this section we will compute the one-loop corrections in spinor electro-
dynamics.
First let us note that the general discussion of sections 18 and 29 leads
us to expect that we will need to add to the free lagrangian

L 0 =iΨ/∂Ψ−mΨΨ−^14 FμνFμν (62.1)
all possible terms whose coefficients have positive or zero mass dimension,
and that respect the symmetries of the original lagrangian. These include
Lorentz symmetry, the U(1) gauge symmetry, and the discretesymmetries
of parity, time reversal, and charge conjugation.
The mass dimensions of the fields (in four spacetime dimensions) are
[Aμ] = 1 and [Ψ] =^32. Gauge invariance requires thatAμappear only in
the form of a covariant derivativeDμ. (Recall that the field strengthFμν
can be expressed as the commutator of two covariant derivatives.) Thus,
the only possible term we could add toL 0 that does not involve the Ψ
field, and that has mass dimension four or less, isεμνρσFμνFρσ. This term,
however, is odd under parity and time reversal. Similarly, there are no terms
meeting all the requirements that involve Ψ: the only candidates contain
eitherγ 5 (e.g.,iΨγ 5 Ψ) and are forbidden by parity, orC(e.g, ΨTCΨ) and
are forbidden by the U(1) symmetry.
Therefore, the theory we will consider is specified byL=L 0 +L 1 , where
L 0 is given by eq. (62.1), and

L 1 =Z 1 eΨ /AΨ +Lct, (62.2)
Lct=i(Z 2 −1)Ψ/∂Ψ−(Zm−1)mΨΨ−^14 (Z 3 −1)FμνFμν. (62.3)
We will use an on-shell renormalization scheme.
We can write the exact photon propagator (in momentum space)as a
geometric series of the form

∆ ̃μν(k) =∆ ̃μν(k) +∆ ̃μρ(k)Πρσ(k)∆ ̃σν(k) +... , (62.4)
whereiΠμν(k) is given by a sum of one-particle irreducible (1PI for short;
see section 14) diagrams with two external photon lines (andthe external
propagators removed), and∆ ̃μν(k) is the free photon propagator,

∆ ̃μν(k) =^1
k^2 −iǫ
(
gμν−(1−ξ)
kμkν
k^2
)
. (62.5)

62: Loop Corrections in Spinor Electrodynamics 370

Here we have used the freedom to addkμorkν terms to put the propa-
gator intogeneralized Feynman gaugeorRξgauge. (The nameRξgauge
has historically been used only in the context of spontaneous symmetry
breaking—see section 85—but we will use it here as well. Rstands for
renormalizableandξstands forξ.) Settingξ= 1 gives Feynman gauge,
and settingξ= 0 gives Lorenz gauge (also known as Landau gauge).
Observable squared amplitudes should not depend on the value ofξ.
This suggests that Πμν(k) should betransverse,

kμΠμν(k) =kνΠμν(k) = 0, (62.6)
so that theξdependent term in∆ ̃μν(k) vanishes when an internal photon
line is attached to Πμν(k). Eq. (62.6) is in fact valid; we will give a proof of
it, based on the Ward identity for the electromagnetic current, in problem
68.1. For now, we will take eq. (62.6) as given. This implies that we can
write

Πμν(k) = Π(k^2 )
(
k^2 gμν−kμkν
)
(62.7)
=k^2 Π(k^2 )Pμν(k), (62.8)
where Π(k^2 ) is a scalar function, andPμν(k) =gμν−kμkν/k^2 is the pro-
jection matrix introduced in section 57.
Note that we can also write

∆ ̃μν(k) =^1
k^2 −iǫ
(
Pμν(k) +ξ
kμkν
k^2
)
. (62.9)

Then, using eqs. (62.8) and (62.9) in eq. (62.4), and summingthe geometric
series, we find

∆ ̃μν(k) = Pμν(k)
k^2 [1−Π(k^2 )]−iǫ
+ξ
kμkν/k^2
k^2 −iǫ
. (62.10)
Theξdependent term should be physically irrelevant (and can be set to
zero by the gauge choiceξ = 0, corresponding to Lorenz gauge). The
remaining term has a pole atk^2 = 0 with residuePμν(k)/[1−Π(0)]. In our
on-shell renormalization scheme, we should have

Π(0) = 0. (62.11)
This corresponds to the field normalization that is needed for validity of
the LSZ formula.

62: Loop Corrections in Spinor Electrodynamics 371

l
k k
k+l
Figure 62.1: The one-loop and counterterm corrections to the photon prop-
agator in spinor electrodynamics.

Let us now turn to the calculation of Πμν(k). The one-loop and coun-
terterm contributions are shown in fig. (62.1). We have

iΠμν(k) = (−1)(iZ 1 e)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Tr
[
S ̃(/ℓ+/k)γμS ̃(/ℓ)γν
]
−i(Z 3 −1)(k^2 gμν−kμkν) +O(e^4 ), (62.12)
where the factor of minus one is for the closed fermion loop, andS ̃(/p) =
(−p/+m)/(p^2 +m^2 −iǫ) is the free fermion propagator in momentum space.
Anticipating thatZ 1 = 1 +O(e^2 ), we setZ 1 = 1 in the first term.
We can write
Tr
[
S ̃(/ℓ+/k)γμS ̃(/ℓ)γν
]
=
∫ 1
0
dx
4 Nμν
(q^2 +D)^2

, (62.13)
where we have combined denominators in the usual way:q=ℓ+xkand

D=x(1−x)k^2 +m^2 −iǫ. (62.14)
The numerator is

4 Nμν= Tr
[
(−/ℓ−k/+m)γμ(−/ℓ+m)γν
]
(62.15)
Completing the trace, we get

Nμν= (ℓ+k)μℓν+ℓμ(ℓ+k)ν−[ℓ(ℓ+k) +m^2 ]gμν. (62.16)
Settingℓ=q−xkand and dropping terms linear inq(because they inte-
grate to zero), we find

Nμν→ 2 qμqν− 2 x(1−x)kμkν−[q^2 −x(1−x)k^2 +m^2 ]gμν. (62.17)
The integrals diverge, and so we analytically continue tod= 4−εdimen-
sions, and replaceewitheμ ̃ε/^2 (so thateremains dimensionless for any
d).

62: Loop Corrections in Spinor Electrodynamics 372

Next we recall a result from problem 14.3,
∫
ddq qμqνf(q^2 ) =
1
d
gμν
∫
ddq q^2 f(q^2 ). (62.18)
This allows the replacement

Nμν→− 2 x(1−x)kμkν+
[(
2
d−^1
)
q^2 +x(1−x)k^2 −m^2
]
gμν. (62.19)
Using the results of section 14, along with a little manipulation of gamma
functions, we can show that

(
2
d−^1
)∫ ddq
(2π)d
q^2
(q^2 +D)^2
=D
∫ ddq
(2π)d
1
(q^2 +D)^2
. (62.20)
Thus we can make the replacement (^2 d−1)q^2 →Din eq. (62.19), and we
find
Nμν→ 2 x(1−x)(k^2 gμν−kμkν). (62.21)

This guarantees that the one-loop contribution to Πμν(k) is transverse (as
we expected) in any number of spacetime dimensions.
Now we evaluate the integral overq, using

μ ̃ε
∫ ddq
(2π)d
1
(q^2 +D)^2
=
i
16 π^2
Γ(ε 2 )
(
4 πμ ̃^2 /D
)ε/ 2
=
i
8 π^2
[ 1
ε
−^12 ln(D/μ^2 )
]
, (62.22)
whereμ^2 = 4πe−γμ ̃^2 , and we have dropped terms of orderεin the last line.
Combining eqs. (62.7), (62.12), (62.13), (62.21), and (62.22), we get

Π(k^2 ) =−
e^2
π^2
∫ 1
0
dxx(1−x)
[
1
ε
−^12 ln(D/μ^2 )
]
−(Z 3 −1) +O(e^4 ). (62.23)
Imposing Π(0) = 0 fixes

Z 3 = 1−
e^2
6 π^2
[
1
ε
−ln(m/μ)
]
+O(e^4 ) (62.24)
and

Π(k^2 ) =
e^2
2 π^2
∫ 1
0
dxx(1−x) ln(D/m^2 ) +O(e^4 ). (62.25)
Next we turn to the fermion propagator. The exact propagatorcan be
written in Lehmann-K ̈all ́en form as

S ̃(/p) =^1
p/+m−iǫ
+
∫∞
m^2 th
ds
ρΨ(s)
p/+
√
s−iǫ
. (62.26)
62: Loop Corrections in Spinor Electrodynamics 373

We see that the first term has a pole at /p=−mwith residue one. This
residue corresponds to the field normalization that is needed for the validity
of the LSZ formula.
There is a problem, however: in quantum electrodynamics, the thresh-
old massmthism, corresponding to the contribution of a fermion and a
zero-energy photon. Thus the second term has a branch point at /p=−m.
The pole in the first term is therefore not isolated, and its residue is ill
defined.
This is a reflection of an underlying infrared divergence, associated with
the massless photon. To deal with it, we must impose an infrared cutoff
that moves the branch point away from the pole. The most direct method
is to change the denominator of the photon propagator fromk^2 tok^2 +m^2 γ,
wheremγis a fictitious photon mass. Ultimately, as in section 26, we must
deal with this issue by computing cross-sections that take into account
detector inefficiencies. In quantum electrodynamics, we must specify the
lowest photon energyωminthat can be detected. Only after computing cross
sections with extra undectable photons, and then summing over them, is
it safe to take the limitmγ→0. It turns out that it is not also necessary
to abandon the on-shell shell renormalization scheme (as wewere forced to
do in masslessφ^3 theory in section 27), as long as the electron is massive.
An alternative is to use dimensional regularization for theinfrared di-
vergences as well as the ultraviolet ones. As discussed in section 25, there
are no soft-particle infrared divergences ford >4 (and no colinear diver-
gences at all in quantum electrodynamics with massive charged particles).
In practice, infrared-divergent integrals are finite away from even-integer
dimensions, just like ultraviolet-divergent integrals. Thus we simply keep
d= 4−εall the way through to the very end, taking theε→0 limit
only after summing over cross sections with extra undetectable photons, all
computed in 4−εdimensions. This method is calculationally the simplest,
but requires careful bookkeeping to segregate the infraredand ultraviolet
singularities. For that reason, we will not pursue it further.
We can write the exact fermion propagator in the form

̃S(/p)−^1 = /p+m−iǫ−Σ(/p), (62.27)
whereiΣ(/p) is given by the sum of 1PI diagrams with two external fermion
lines (and the external propagators removed). The fact that ̃S(/p) has a pole
at /p=−mwith residue one implies that Σ(−m) = 0 and Σ′(−m) = 0; this
fixes the coefficientsZ 2 andZm. As we will see, we must have an infrared
cutoff in place in order to have a finite value for Σ′(−m).
Let us now turn to the calculation of Σ(/p). The one-loop and counter-

62: Loop Corrections in Spinor Electrodynamics 374

p p+l p p
l
p
Figure 62.2: The one-loop and counterterm corrections to the fermion prop-
agator in spinor electrodynamics.

term contributions are shown in fig. (62.2). We have

iΣ(/p) = (iZ 1 e)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
[
γνS ̃(/p+ /ℓ)γμ
]
∆ ̃μν(ℓ)
−i(Z 2 −1)/p−i(Zm−1)m+O(e^4 ). (62.28)
It is simplest to work in Feynman gauge, where we take
∆ ̃μν(ℓ) = gμν
ℓ^2 +m^2 γ−iǫ

; (62.29)
here we have included the fictitious photon massmγas an infrared cutoff.
We now apply the usual bag of tricks to get

iΣ(/p) =e^2 μ ̃ε
∫ 1
0
dx
∫ ddq
(2π)d
N
(q^2 +D)^2
−i(Z 2 −1)/p−i(Zm−1)m+O(e^4 ), (62.30)
whereq=ℓ+xpand

D=x(1−x)p^2 +xm^2 + (1−x)m^2 γ, (62.31)
N=γμ(−p/−/ℓ+m)γμ
=−(d−2)(/p+ /ℓ)−dm
=−(d−2)[/q+ (1−x)/p]−dm , (62.32)
where we have used (from section 47)γμγμ=−dandγμpγ/μ = (d−2)/p.
The term linear inqintegrates to zero, and then, using eq. (62.22), we get

Σ(/p) = −
e^2
8 π^2
∫ 1
0
dx
(
(2−ε)(1−x)/p+ (4−ε)m
)[ 1
ε
−^12 ln(D/μ^2 )
]
−(Z 2 −1)/p−(Zm−1)m+O(e^4 ). (62.33)
62: Loop Corrections in Spinor Electrodynamics 375

p p+l p +l p
l
Figure 62.3: The one-loop correction to the photon-fermion-fermion vertex
in spinor electrodynamics.

We see that finiteness of Σ(/p) requires

Z 2 = 1−
e^2
8 π^2
(
1
ε
+ finite
)
+O(e^4 ), (62.34)
Zm= 1−
e^2
2 π^2
(
1
ε
+ finite
)
+O(e^4 ). (62.35)
We can impose Σ(−m) = 0 by writing

Σ(/p) =
e^2
8 π^2
[∫ 1
0
dx
(
(1−x)/p+ 2m
)
ln(D/D 0 ) +κ 2 (/p+m)
]
+O(e^4 ),
(62.36)
whereD 0 isDevaluated atp^2 =−m^2 ,

D 0 =x^2 m^2 + (1−x)m^2 γ, (62.37)
andκ 2 is a constant to be determined. We fixκ 2 by imposing Σ′(−m) = 0.
In differentiating with respect to /p, we take thep^2 inD, eq. (62.31), to be
−/p^2 ; we find

κ 2 =− 2
∫ 1
0
dxx(1−x^2 )m^2 /D 0
=−2 ln(m/mγ) + 1, (62.38)
where we have dropped terms that go to zero with the infrared cutoffmγ.
Next we turn to the loop correction to the vertex. We define thevertex
functioniVμ(p′,p) as the sum of one-particle irreducible diagrams with one
incoming fermion with momentump, one outgoing fermion with momentum
p′, and one incoming photon with momentumk=p′−p. The original vertex
iZ 1 eγμis the first term in this sum, and the diagram of fig. (62.3) is the
second. Thus we have

iVμ(p′,p) =iZ 1 eγμ+iV1 loopμ (p′,p) +O(e^5 ), (62.39)
62: Loop Corrections in Spinor Electrodynamics 376

where

iVμ1 loop(p′,p) = (ie)^3
(
1
i
) 3 ∫ d (^4) ℓ
(2π)^4
[
γρS ̃(/p′+/ℓ)γμS ̃(/p+/ℓ)γν
]
∆ ̃νρ(ℓ).
(62.40)
We again use eq. (62.29) for the photon propagator, and combine denomi-
nators in the usual way. We then get
iVμ1 loop(p′,p) =e^3
∫
dF 3
∫ d (^4) q
(2π)^4
Nμ
(q^2 +D)^3

, (62.41)
where the integral over Feynman parameters is
∫
dF 3 ≡ 2

∫ 1
0
dx 1 dx 2 dx 3 δ(x 1 +x 2 +x 3 −1), (62.42)
and

q=ℓ+x 1 p+x 2 p′, (62.43)
D=x 1 (1−x 1 )p^2 +x 2 (1−x 2 )p′^2 − 2 x 1 x 2 p·p′
+ (x 1 +x 2 )m^2 +x 3 m^2 γ, (62.44)
Nμ=γν(−p/′−/ℓ+m)γμ(−p/−/ℓ+m)γν
=γν[−/q+x 1 p/−(1−x 2 )/p′+m]γμ[−/q−(1−x 1 )/p+x 2 p/′+m]γν
=γν/qγμ/qγν+N ̃μ+ (linear inq), (62.45)
where

N ̃μ=γν[x 1 p/−(1−x 2 )/p′+m]γμ[−(1−x 1 )/p+x 2 p/′+m]γν. (62.46)
The terms linear inqin eq. (62.45) integrate to zero, and only the first term
is divergent. After continuing toddimensions, we can use eq. (62.18) to
make the replacement

γν/qγμ/qγν→
1
d
q^2 γνγργμγργν. (62.47)
Then we useγργμγρ= (d−2)γμtwice to get

γν/qγμ/qγν→
(d−2)^2
d
q^2 γμ. (62.48)
Performing the usual manipulations, we find

Vμ1 loop(p′,p) =
e^3
8 π^2
[(
1
ε
− 1 −^12
∫
dF 3 ln(D/μ^2 )
)
γμ+^14
∫
dF 3
N ̃μ
D
]
.
(62.49)
62: Loop Corrections in Spinor Electrodynamics 377

From eq. (62.39), we see that finiteness ofVμ(p′,p) requires

Z 1 = 1−
e^2
8 π^2
(
1
ε
+ finite
)
+O(e^4 ). (62.50)
To completely fixVμ(p′,p), we need a suitable condition to impose on it.
We take this up in the next section.

Problems
62.1) Show that adding agauge fixing term −^12 ξ−^1 (∂μAμ)^2 toLresults in
eq. (62.9) as the photon propagator. Explain whyξ= 0 corresponds
to Lorenz gauge,∂μAμ= 0.

62.2) Find the coefficients ofe^2 /εinZ 1 , 2 , 3 ,minRξgauge. In particular,
show thatZ 1 =Z 2 = 1 +O(e^4 ) in Lorenz gauge.

62.3) Consider the six one-loop diagrams with four externalphotons (and
no external fermions). Show that, even though each diagram is log-
arithmically divergent, their sum is finite. Use gauge invariance to
explain why this must be the case.

63: The Vertex Function in Spinor Electrodynamics 378

63 The Vertex Function in Spinor Electrodynamics (62)
Electrodynamics
Prerequisite: 62
In the last section, we computed the one-loop contribution to the vertex
functionVμ(p′,p) in spinor electrodynamics, wherepis the four-momentum
of an incoming electron (or outgoing positron), andp′is the four-momentum
of an outgoing electron (or incoming positron). We left openthe issue of
the renormalization condition we wish to impose onVμ(p′,p).
For the theories we have studied previously, we have usuallymade the
mathematically convenient (but physically obscure) choice to define the
coupling constant as the value of the vertex function when all external four-
momenta are set to zero. However, in the case of spinor electrodynamics,
the masslessness of the photon gives us the opportunity to dosomething
more physically meaningful: we can define the coupling constant as the
value of the vertex function when all three particles are on shell:p^2 =p′^2 =
−m^2 , andq^2 = 0, whereq≡p′−pis the photon four-momentum. Because
the photon is massless, these three on-shell conditions arecompatible with
momentum conservation.
To be more precise, let us sandwichVμ(p′,p) between the spinor factors
that are appropriate for an incoming electron with momentumpand an
outgoing electron with momentump′, impose the on-shell conditions, and
define the electron chargeevia

us′(p′)Vμ(p′,p)us(p)
∣∣
∣∣
p^2 =p′^2 =−m^2
(p′−p)^2 =0
=eus′(p′)γμus(p)
∣∣
∣∣
p^2 =p′^2 =−m^2
(p′−p)^2 =0
. (63.1)
This definition is in accord with the usual one provided by Coulomb’s
law. To see why, consider the process of electron-electron scattering. Ac-
cording to the general discussion in section 19, we compute the exact ampli-
tude for this process by using tree diagrams with exact internal propagators
and vertices, as shown in fig. (63.1). In the last section, we renormalized
the photon propagator so that it approaches its tree-level value∆ ̃μν(q)
whenq^2 →0. And we have just chosen to renormalize the electron-photon
vertex function by requiring it to approach its tree-level valueeγμ when
q^2 →0, and when sandwiched between external spinors for on-shell incom-
ing and outgoing electrons. Therefore, asq^2 →0, the first two diagrams
in fig. (63.1) approach the tree-level scattering amplitude, with the electron
charge equal toe. Furthermore, the third diagram does not have a pole at
q^2 = 0, and so can be neglected in this limit. Physically,q^2 →0 means
that the electron’s momentum changes very little during thescattering.
Measuring a slight deflection in the trajectory of one charged particle (due

63: The Vertex Function in Spinor Electrodynamics 379

p 1
p 2
p 1
p 2
p 1
p 2
p 2
p 1
p 1 p 1
p 2 p 2
p 1 p 1 p 1 p 2
Figure 63.1: Diagrams for the exact electron-electron scattering amplitude.
The vertices and photon propagator are exact; external lines stand for the
usualuanduspinor factors, times the unit residue of the pole atp^2 =−m^2.

to the presence of another) is how we measure the coefficient inCoulomb’s
law. Thus, eq. (63.1) corresponds to this traditional definition of the charge
of the electron.
We can simplify eq. (63.1) by noting that the on-shell conditions actually
enforcep′=p. So we can rewrite eq. (63.1) as

us(p)Vμ(p,p)us(p) =eus(p)γμus(p)
= 2epμ, (63.2)
wherep^2 =−m^2 is implicit. We have takens′=s, because otherwise the
right-hand side vanishes (and hence does not specify a valuefore).
Now we can use eq. (63.2) to completely determineVμ(p′,p). Using the
freedom to choose the finite part ofZ 1 , we write

Vμ(p′,p) =eγμ−
e^3
16 π^2
∫
dF 3
[(
ln(D/D 0 )+2κ 1
)
γμ−
Nμ
2 D
]
+O(e^5 ),(63.3)
where

D=x 1 (1−x 1 )p^2 +x 2 (1−x 2 )p′^2 − 2 x 1 x 2 p·p′
+ (x 1 +x 2 )m^2 +x 3 m^2 γ, (63.4)
D 0 isDevaluated atp′=pandp^2 =−m^2 ,

D 0 = (x 1 +x 2 )^2 m^2 +x 3 m^2 γ
= (1−x 3 )^2 m^2 +x 3 m^2 γ, (63.5)
and

Nμ=γν[x 1 p/−(1−x 2 )/p′+m]γμ[−(1−x 1 )/p+x 2 p/′m]γν; (63.6)
63: The Vertex Function in Spinor Electrodynamics 380

Nμwas calledN ̃μin section 62, but we have dropped the tilde for notational
convenience.
We fix the constantκ 1 in eq. (63.3) by imposing eq. (63.2). This yields

4 κ 1 pμ=
∫
dF 3
us(p)N 0 μus(p)
2 D 0
, (63.7)
whereN 0 μisNμwithp′=pandp^2 =p′^2 =−m^2.
So now we must evaluateuN 0 μu. To do so, we first write

Nμ=γν(/a 1 +m)γμ(/a 2 +m)γν, (63.8)
where

a 1 =x 1 p−(1−x 2 )p′,
a 2 =x 2 p′−(1−x 1 )p. (63.9)
Now we use the gamma matrix contraction identities to get

Nμ= 2/a 2 γμ/a 1 + 4m(a 1 +a 2 )μ+ 2m^2 γμ. (63.10)
Here we have setd= 4, because we have already removed the divergence
and taken the limitε→0. Settingp′ =p, and using /pu=−muand
up/= −mu, along withuγμu = 2pμ anduu = 2m, and recalling that
x 1 +x 2 +x 3 = 1, we find

uN 0 μu= 4(1− 4 x 3 +x^23 )m^2 pμ. (63.11)
Using eqs. (63.5), (63.7), and (63.11), we get

κ 1 =
1
2
∫
dF 3
1 − 4 x 3 +x^23
(1−x 3 )^2 +x 3 m^2 γ/m^2
=
∫ 1
0
dx 3 (1−x 3 )
1 − 4 x 3 +x^23
(1−x 3 )^2 +x 3 m^2 γ/m^2
=−2 ln(m/mγ) +^52 (63.12)
in the limit ofmγ→0. We see that an infrared regulator is necessary for
the vertex function as well as the fermion propagator.
Now that we haveVμ(p′,p), we can extract some physics from it. Con-
sider again the process of electron-electron scattering, shown in fig. (63.1).
In order to compute the contributions of these diagrams, we must evalu-
ateus′(p′)Vμ(p′,p)us(p) withp^2 =−p′^2 =−m^2 , but withq^2 = (p′−p)^2
arbitrary.

63: The Vertex Function in Spinor Electrodynamics 381

To evaluateu′Nμu, we start with eq. (63.10), and use the anticommu-
tation relations of the gamma matrices to move all the /p’s inNμto the far
right (where we can use /pu=−mu) and all the /p′’s to the far left (where
we can useu′p/′=−mu′). This results in

Nμ→[4(1−x 1 −x 2 +x 1 x 2 )p·p′+ 2(2x 1 −x^21 +2x 2 −x^22 )m^2 ]γμ
+ 4m(x^21 −x 2 +x 1 x 2 )pμ+ 4m(x^22 −x 1 +x 1 x 2 )p′μ. (63.13)
Next, replacep·p′with−^12 q^2 −m^2 , group thepμandp′μterms intop′+p
andp′−pcombinations, and make use ofx 1 +x 2 +x 3 = 1 to simplify some
coefficients. The result is

Nμ→2[(1− 2 x 3 −x^23 )m^2 −(x 3 +x 1 x 2 )q^2 ]γμ
− 2 m(x 3 −x^23 )(p′+p)μ
− 2 m[(x 1 +x^21 )−(x 2 +x^22 )](p′−p)μ. (63.14)
In the denominator, setp^2 =p′^2 =−m^2 andp·p′=−^12 q^2 −m^2 to get

D→x 1 x 2 q^2 + (1−x 3 )^2 m^2 +x 3 m^2 γ. (63.15)
Note that the right-hand side of eq. (63.15) is symmetric underx 1 ↔x 2.
Thus the last line of eq. (63.14) will vanish when we integrateu′Nμu/D
over the Feynman parameters. Finally, we use the Gordon identity from
section 38,
u′(p′+p)μu=u′[2mγμ+ 2iSμνqν]u , (63.16)

whereSμν= 4 i[γμ,γν], to get

Nμ→2[(1− 4 x 3 +x^23 )m^2 −(x 3 +x 1 x 2 )q^2 ]γμ
− 4 im(x 3 −x^23 )Sμνqν. (63.17)
So now we have

us′(p′)Vμ(p′,p)us(p) =eu′
[
F 1 (q^2 )γμ−miF 2 (q^2 )Sμνqν
]
u , (63.18)
where we have defined theform factors

F 1 (q^2 ) = 1−
e^2
16 π^2
∫
dF 3
[
ln
(
1 +
x 1 x 2 q^2 /m^2
(1−x 3 )^2
)
+
1 − 4 x 3 +x^23
(1−x 3 )^2 +x 3 m^2 γ/m^2
+
(x 3 +x 1 x 2 )q^2 /m^2 −(1− 4 x 3 +x^23 )
x 1 x 2 q^2 /m^2 + (1−x 3 )^2 +x 3 m^2 γ/m^2
]
+O(e^4 ), (63.19)
F 2 (q^2 ) =
e^2
8 π^2
∫
dF 3
x 3 −x^23
x 1 x 2 q^2 /m^2 + (1−x 3 )^2
+O(e^4 ). (63.20)
63: The Vertex Function in Spinor Electrodynamics 382

We have setmγ= 0 in eq. (63.20), and in the logarithm term in eq. (63.19),
because these terms do not suffer from infrared divergences.
We can simplifyF 2 (q^2 ) by using the delta function indF 3 to do the
integral overx 2 (which replacesx 2 with 1−x 3 −x 1 ), making the change of
variablex 1 = (1−x 3 )y, and performing the integral overx 3 from zero to
one; the result is

F 2 (q^2 ) =
e^2
8 π^2
∫ 1
0
dy
1 −y(1−y)q^2 /m^2
+O(e^4 ). (63.21)
This last integral can also be done in closed form, but we willbe mostly
interested in its value atq^2 = 0, corresponding to an on-shell photon:

F 2 (0) = 2 απ+O(α^2 ), (63.22)
whereα=e^2 / 4 π= 1/ 137 .036 is the fine-structure constant. We will explore
the physical consequences of eq. (63.22) in the next section.

Problems
63.1) The most general possible form ofu′Vμ(p′,p)uis a linear combination
ofγμ,pμ, andp′μsandwiched betweenu′andu, with coefficients that
depend onq^2. (The only other possibility is to include terms withγ 5 ,
butγ 5 does not appear in the tree-level propagators or vertex, andso
it cannot be generated in any Feynman diagram; this is a consequence
of parity conservation.) Thus we can write

us′(p′)Vμ(p′,p)us(p) =eu′[A(q^2 )γμ+B(q^2 )(p′+p)μ
+C(q^2 )(p′−p)μ]u. (63.23)
a) Use gauge invariance to show thatqμu′Vμ(p′,p)u= 0, and deter-
mine the consequences forA,B, andC.
b) ExpressF 1 andF 2 in terms ofA,B, andC.
64: The Magnetic Moment of the Electron 383

64 The Magnetic Moment of the Electron (63)
Prerequisite: 63
In the last section, we computed the one-loop contribution to the vertex
functionVμ(p′,p) in spinor electrodynamics, wherepis the four-momentum
of an incoming electron, andp′is the four-momentum of an outgoing elec-
tron. We found

us′(p′)Vμ(p′,p)us(p) =eu′
[
F 1 (q^2 )γμ−miF 2 (q^2 )Sμνqν
]
u , (64.1)
whereq=p′−pis the four-momentum of the photon (treated as incoming),
and with complicated expressions for theform factorsF 1 (q^2 ) andF 2 (q^2 ).
For our purposes in this section, all we will need to know is that

F 1 (0) = 1 exactly,
F 2 (0) = 2 απ+O(α^2 ). (64.2)
Eq. (64.1) follows from a quantum action of the form

Γ =
∫
d^4 x
[
eF 1 (0)Ψ /AΨ + 2 emF 2 (0)FμνΨSμνΨ +...
]
, (64.3)
where the ellipses stand for terms with more derivatives. The displayed
terms yield the vertex factor of eq. (64.1) withq^2 = 0. To see this, recall
that an incoming photon translates into a factor ofAμ∼ε∗μeiqx, and there-
fore ofFμν∼i(qμε∗ν−qνε∗μ)eiqx; the two terms inFμνcancel the extra factor
of one half in the second term in eq. (64.3).
Now we will see what eq. (64.3) predicts for themagnetic moment of
the electron. We define the magnetic moment by the following procedure.
We take the photon fieldAμto be a classical field that corresponds to a
constant magnetic field in thezdirection:A^0 = 0 andA= (0,Bx,0). This
yieldsF 12 =−F 21 =B, with all other components ofFμνvanishing. Then
we define a normalized state of an electron at rest, with spin up along the
zaxis:
|e〉≡

∫
dpf ̃ (p)b†+(p)| 0 〉, (64.4)
where the wave packet is rotationally invariant (so that there is no orbital
angular momentum) and sharply peaked atp= 0, something like

f(p)∼exp(−a^2 p^2 /2) (64.5)
witha≪ 1 /m. We normalize the wave packet by

∫ ̃
dp|f(p)|^2 = 1; then we
have〈e|e〉= 1.

64: The Magnetic Moment of the Electron 384

Now we define the interaction hamiltonian as what we get from the
two displayed terms in eq. (64.3), using our specified fieldAμ, and with the
form-factor values of eq. (64.2):

H 1 ≡−eB
∫
d^3 xΨ
[
xγ^2 + 2 πmα S^12
]
Ψ. (64.6)
Then the electron’s magnetic momentμis specified by

μB≡−〈e|H 1 |e〉. (64.7)
In quantum mechanics in general, if we identifyH 1 as the piece of the
hamiltonian that is linear in the external magnetic field, then eq. (64.7)
defines the magnetic moment of a normalized quantum state with definite
angular momentum in theBdirection.
Now we turn to the computation. We need to evaluate〈e|Ψα(x)Ψβ(x)|e〉.
Using the usual plane-wave expansions, we have

〈 0 |b+(p′)Ψα(x)Ψβ(x)b†+(p)| 0 〉=u+(p′)αu+(p)βei(p−p
′)x
. (64.8)

Thus we get

〈e|H 1 |e〉=−eB
∫
dp ̃dp ̃′d^3 x ei(p−p′)x
×f∗(p′)u+(p′)
[
xγ^2 + 2 πmα S^12
]
u+(p)f(p). (64.9)
We can write the factor ofxas−i∂p 1 acting onei(p−p
′)x
, and integrate
by parts to put this derivative ontou+(p)f(p); the wave packets kill any
surface terms. Then we can complete the integral overd^3 xto get a factor
of (2π)^3 δ^3 (p′−p), and do the integral overdp ̃′. The result is

〈e|H 1 |e〉=−eB
∫ dp ̃
2 ω
f∗(p)u+(p)
[
iγ^2 ∂p 1 + 2 πmα S^12
]
u+(p)f(p).
(64.10)
Suppose the∂p 1 acts onf(p). Since f(p) is rotationally invariant, the
result is odd inp 1. We then useu+(p)γiu+(p) = 2pito conclude that this
term is odd in bothp 1 andp 2 , and hence integrates to zero.
The remaining contribution from the first term has the∂p 1 acting on
u+(p). Recall from section 38 that

us(p) = exp(iηpˆ·K)us( 0 ), (64.11)
whereKj=Sj^0 = 2 iγjγ^0 is the boost matrix,pˆis a unit vector in thep
direction, andη= sinh−^1 (|p|/m) is the rapidity. Since the wave packet is

64: The Magnetic Moment of the Electron 385

sharply peaked atp= 0, we can expand eq. (64.11) to linear order inp,
take the derivative with respect top 1 , and then setp= 0; the result is

∂p 1 u+(p)
∣∣
∣
p=0
=miK^1 u+( 0 )
= − 21 mγ^1 γ^0 u+( 0 )
= − 21 mγ^1 u+( 0 ), (64.12)
where we usedγ^0 us( 0 ) =us( 0 ) to get the last line. Then we have

u+(p)iγ^2 ∂p 1 u+(p)
∣∣
∣
p=0
=u+( 0 ) 2 −miγ^2 γ^1 u+( 0 )
=m^1 u+( 0 )S^12 u+( 0 ) (64.13)
Plugging this into eq. (64.10) yields

〈e|H 1 |e〉=−eB
∫ ̃
dp
2 ω
|f(p)|^2
(
1 + 2 απ
)
1
mu+(^0 )S
(^12) u
+(^0 )

= −
eB
2 m^2
(
1 + 2 απ
)
u+( 0 )S^12 u+( 0 ). (64.14)
Next we useS^12 u±( 0 ) =±^12 u±( 0 ) andu±( 0 )u±( 0 ) = 2mto get

〈e|H 1 |e〉=−
eB
2 m
(
1 + 2 απ
)
. (64.15)

Comparing with eq. (64.7), we see that the magnetic moment ofthe electron
is

μ=g
1
2
e
2 m
, (64.16)
wheree/ 2 mis theBohr magneton, the extra factor of one-half is for the
electron’s spin (a classical spinning ball of charge would have a magnetic
moment equal to the Bohr magneton times its angular momemtum), and
gis theLand ́e g factor, given by

g= 2
(
1 + 2 απ+O(α^2 )
)
. (64.17)

Sinceg can be measured to high precision, calculations of μprovide a
stringent test of spinor electrodynamics. Corrections up through theα^4
term have been computed; the result is currently in good agreement with
experiment.

Problems
64.1) Let the wave packet bef(p)∼exp(−a^2 p^2 /2)Yℓm(ˆp), whereYℓm(ˆp)
is a spherical harmonic. Find the contribution of the orbital angular
momentum to the magnetic moment.

65: Loop Corrections in Scalar Electrodynamics 386

65 Loop Corrections in Scalar Electrodynamics (61, 62)
Electrodynamics
Prerequisite: 61, 62
In this section we will compute the one-loop corrections in scalar electro-
dynamics. We will concentrate on the divergent parts of the diagrams,
enabling us to compute the renormalizingZfactors in theMS scheme, and
hence the beta functions. This gives us the most important qualitative in-
formation about the theory: whether it becomes strongly coupled at high
or low energies.
Our lagrangian for scalar electrodynamics in section 61 already includes
all possible terms whose coefficients have positive or zero mass dimension,
and that respect Lorentz symmetry, the U(1) gauge symmetry,parity, time
reversal, and charge conjugation. Therefore, the theory wewill consider is

L=L 0 +L 1 , (65.1)
L 0 =−∂μφ†∂μφ−m^2 φ†φ−^14 FμνFμν, (65.2)
L 1 =iZ 1 e[φ†∂μφ−(∂μφ†)φ]Aμ−Z 4 e^2 φ†φAμAμ
−^14 Zλλ(φ†φ)^2 +Lct, (65.3)
Lct=−(Z 2 −1)∂μφ†∂μφ−(Zm−1)m^2 φ†φ−^14 (Z 3 −1)FμνFμν. (65.4)
We will use theMS renormalization scheme to fix the values of theZ’s.
We begin with the photon self-energy, Πμν(k). The one-loop and coun-
terterm contributions are shown in fig. (65.1). We have

iΠμν(k) = (iZ 1 e)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
(2ℓ+k)μ(2ℓ+k)ν
((ℓ+k)^2 +m^2 )(ℓ^2 +m^2 )

(− 2 iZ 4 )e^2 gμν
∫
d^4 ℓ
(2π)^4
1
ℓ^2 +m^2
−i(Z 3 −1)(k^2 gμν−kμkμ) +... , (65.5)
where the ellipses stand for higher-order (ine^2 and/orλ) terms. We can
setZi= 1 +O(e^2 ,λ) in the first two terms.
It will prove convenient to combine these first two terms into

iΠμν(k) =e^2
∫
d^4 ℓ
(2π)^4
Nμν
((ℓ+k)^2 +m^2 )(ℓ^2 +m^2 )
−i(Z 3 −1)(k^2 gμν−kμkμ) +... , (65.6)
65: Loop Corrections in Scalar Electrodynamics 387

where
Nμν= (2ℓ+k)μ(2ℓ+k)ν−2[(ℓ+k)^2 +m^2 ]gμν. (65.7)

Then we continue toddimensions, replaceewitheμ ̃ε/^2 , and combine the
denominators with Feynman’s formula; the result is

iΠμν(k) =e^2 μ ̃ε
∫ 1
0
dx
∫ ddq
(2π)d
Nμν
(q^2 +D)^2
−i(Z 3 −1)(k^2 gμν−kμkμ) +... , (65.8)
whereq=ℓ+xkandD=x(1−x)k^2 +m^2. The numerator is

Nμν = (2q+ (1− 2 x)k)μ(2q+ (1− 2 x)k)ν−2[(q+ (1−x)k)^2 +m^2 ]gμν
= 4qμqν+ (1− 2 x)^2 kμkν−2[q^2 + (1−x)^2 k^2 +m^2 ]gμν
+ (linear inq)
→ 4 d−^1 gμνq^2 + (1− 2 x)^2 kμkν−2[q^2 + (1−x)^2 k^2 +m^2 ]gμν, (65.9)
where we used the symmetric-integration identity from problem 14.3 to get
the last line. We can rearrange eq. (65.9) into

Nμν= 2
(
2
d−^1
)
gμνq^2 + (1− 2 x)^2 kμkν−2[(1−x)^2 k^2 +m^2 ]gμν. (65.10)
Now we recall from section 62 that, whenq^2 is integrated against (q^2 +D)−^2 ,
we can make the replacement (^2 d−1)q^2 →D; thus we have

Nμν → 2 Dgμν+ (1− 2 x)^2 kμkν−2[(1−x)^2 k^2 +m^2 ]gμν
= (1− 2 x)^2 kμkν−2(1− 2 x)(1−x)k^2 gμν. (65.11)
Next we note that if we make the change of variablex=y+^12 , then we
haveD= (1−^14 y^2 )k^2 +m^2 , andyis integrated from−^12 to +^12. Therefore,
any term inNμνthat is even inywill integrate to zero. We then get

Nμν = 4y^2 kμkν−2(2y^2 −y)k^2 gμν
→ − 4 y^2 (k^2 gμν−kμkν). (65.12)
Thus we see that Πμν(k) is transverse, as expected.
Performing the integral overqin eq. (65.8), and focusing on the diver-
gent part, we get

̃με
∫ ddq
(2π)d
1
(q^2 +D)^2
=
i
8 π^2
1
ε
+O(ε^0 ). (65.13)
65: Loop Corrections in Scalar Electrodynamics 388

l
k k k k k k
k+l
l
Figure 65.1: The one-loop and counterterm corrections to the photon prop-
agator in scalar electrodynamics.

l
k k
k k
l
k k
l
k k+l k
Figure 65.2: The one-loop and counterterm corrections to the scalar prop-
agator in scalar electrodynamics.

Then performing the integral overyyields

∫ 1 / 2
− 1 / 2
dy Nμν=−^13 (k^2 gμν−kμkν). (65.14)
Combining eqs. (65.8), (65.13), and (65.14), we get

Πμν(k) = Π(k^2 )(k^2 gμν−kμkν), (65.15)
where

Π(k^2 ) = −
e^2
24 π^2
1
ε
+ finite−(Z 3 −1) +.... (65.16)
Thus we find, in theMS scheme,

Z 3 = 1−
e^2
24 π^2
1
ε
+.... (65.17)
Now we turn to the one-loop corrections to the scalar propagator, shown
in fig. (65.2). It will prove very convenient to work in Lorenzgauge, where

65: Loop Corrections in Scalar Electrodynamics 389

the photon propagator is

∆ ̃μν(ℓ) =Pμν(ℓ)
ℓ^2 −iǫ
, (65.18)
withPμν(ℓ) =gμν−ℓμℓν/ℓ^2. The diagrams in fig. (65.2) then yield

iΠφ(k^2 ) = (iZ 1 e)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Pμν(ℓ)(ℓ+ 2k)μ(ℓ+ 2k)ν
ℓ^2 ((ℓ+k)^2 +m^2 )

(− 2 iZ 4 e^2 gμν)
(
1
i
)∫ d (^4) ℓ
(2π)^4
Pμν(ℓ)
ℓ^2 +m^2 γ
(−iλ)
(
1
i
)∫ d (^4) ℓ
(2π)^4
1
ℓ^2 +m^2
−i(Z 2 −1)k^2 −i(Zm−1)m^2 +.... (65.19)
In the second line,mγis a fictitious photon mass; it appears here as an
infrared regulator.
We can setZi= 1 +O(e^2 ,λ) in the first three lines. Continuing tod
dimensions, making the replacementse→eμ ̃ε/^2 andλ→λ ̃με, and using
the relationsℓμPμν(ℓ) =ℓνPμν(ℓ) = 0 andgμνPμν(ℓ) =d−1, we get

iΠφ(k^2 ) = 4e^2 μ ̃ε
∫ ddℓ
(2π)d
Pμν(ℓ)kμkν
ℓ^2 ((ℓ+k)^2 +m^2 )
−2(d−1)e^2 μ ̃ε
∫
ddℓ
(2π)d
1
ℓ^2 +m^2 γ
−λμ ̃ε
∫
d^4 ℓ
(2π)^4
1
ℓ^2 +m^2
−i(Z 2 −1)k^2 −i(Zm−1)m^2 +.... (65.20)
We evaluate the second and third lines via

μ ̃ε
∫ ddℓ
(2π)d
1
ℓ^2 +m^2
=−
i
8 π^2
1
ε
m^2 +O(ε^0 ). (65.21)
Then, taking the limitm^2 →0 (withεfixed) in eq. (65.21) shows that the
second line of eq. (65.20) vanishes when the infrared regulator is removed.
To evaluate the first line of eq. (65.20), we multiply the numerator and
denominator byℓ^2 and use Feynman’s formula to get

∫
ddℓ
(2π)d
ℓ^2 Pμν(ℓ)kμkν
ℓ^2 ℓ^2 ((ℓ+k)^2 +m^2 )
=
∫
dF 3
∫
ddq
(2π)d
N
(q^2 +D)^3
, (65.22)
65: Loop Corrections in Scalar Electrodynamics 390

l
l
l+k k
l
l l+k k
l
l k
l+k
k
Figure 65.3: The one-loop corrections to the three-point vertex in scalar
electrodynamics.

whereq=ℓ+x 3 k,D=x 3 (1−x 3 )k^2 +x 3 m^2 , and

N =ℓ^2 k^2 −(ℓ·k)^2
= (q−x 3 k)^2 k^2 −(q·k−x 3 k^2 )^2
=q^2 k^2 −(q·k)^2 + (linear inq)
→q^2 k^2 −d−^1 q^2 k^2. (65.23)
Now we use

̃με
∫
ddq
(2π)d
q^2
(q^2 +D)^3
=
i
8 π^2
1
ε
+O(ε^0 ). (65.24)
Combining eqs. (65.20–65.24), and requiring Πφ(k^2 ) to be finite, we find

Z 2 = 1 +
3 e^2
8 π^2
1
ε
+... , (65.25)
Zm= 1 +
λ
8 π^2
1
ε
+... (65.26)
in theMS scheme.
Now we turn to the one-loop corrections to the three-point (scalar–
scalar–photon) vertex, shown in fig. (65.3). In order to simplify the calcu-
lation of the divergent terms as much as possible, we have chosen a special
set of external momenta. (If we wanted the complete vertex function, in-
cluding the finite terms, we would need to use a general set of external
momenta.) We take the incoming scalar to have zero four-momentum, and

65: Loop Corrections in Scalar Electrodynamics 391

the photon (treated as incoming) to have four-momentumk; then, by mo-
mentum conservation, the outgoing scalar also has four-momentumk. We
take the internal photon to have four-momentumℓ.
Now comes the magic of Lorenz gauge: in the second and third diagrams
of fig. (65.3), the vertex factor for the leftmost vertex isieℓμ, and this is
zero when contracted with thePμν(ℓ) of the internal photon propagator.
Thus the second and third diagrams vanish.
Alas, we will have to do some more work to evaluate the first andfourth
diagrams. We have

iVμ 3 (k,0) =ieZ 1 kμ
+ (iZ 1 e)(− 2 iZ 4 e^2 gμν)
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Pνρ(ℓ)(ℓ+ 2k)ρ
ℓ^2 ((ℓ+k)^2 +m^2 )

(−iZλλ)(iZ 1 e)
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
(2ℓ+k)μ
(ℓ^2 +m^2 )((ℓ+k)^2 +m^2 )
+.... (65.27)
We can setZi= 1 +O(e^2 ,λ) in the second and third lines. We then do the
usual manipulations; the integral in the third line becomes
∫ 1
0
dx
∫
ddq
(2π)d
2 qμ+ (1− 2 x)kμ
(q^2 +D)^2
, (65.28)
whereq=ℓ+xkandD=x(1−x)k^2 +m^2. The term linear inqvanishes
upon integration overq, and the term linear inkvanishes upon integration
overx. Thus the third line of eq. (65.27) evaluates to zero.
To evaluate the second line of eq. (65.27), we note that, sincePνρ(ℓ)ℓρ=
0, it already has an overall factor ofk. We can then treatkas infinitesi-
mal, and setk= 0 in the denominator. We can then use the symmetric-
integration identity to make the replacementℓνℓρ/ℓ^2 →d−^1 gνρin the nu-
merator. Putting all of this together, and using eq. (65.13), we find

Vμ 3 (k,0)/e=Z 1 kμ−
3 e^2
8 π^2
1
ε
kμ+O(ε^0 ) +... , (65.29)
and so

Z 1 = 1 +
3 e^2
8 π^2
1
ε
+... , (65.30)
in theMS scheme.
Next up is the four-point, scalar–scalar–photon–photon vertex. Because
the tree-level vertex factor,− 2 iZ 4 e^2 gμν, does not depend on the external
four-momenta, we can simply set them all to zero. Then, whenever an

65: Loop Corrections in Scalar Electrodynamics 392

l
l
l
l
Figure 65.4: The nonvanishing one-loop corrections to the scalar–scalar–
photon–photon vertex in scalar electrodynamics (in Lorenzgauge with van-
ishing external momenta).

internal photon line attaches to an external scalar with a three-point vertex,
the diagram is zero, for the same reason that the second and third diagrams
of fig. (65.3) were zero. This kills a lot of diagrams; the survivors are shown
in fig. (65.4). We have

iVμν 4 (0, 0 ,0) =− 2 iZ 4 e^2 gμν
+ (− 2 iZ 4 e^2 )^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
gμρPρσ(ℓ)gσν
ℓ^2 (ℓ^2 +m^2 )

(μ↔ν)
(iZ 1 e)^2 (−iZλλ)
(
1
i
) 3 ∫ d (^4) ℓ
(2π)^4
(2ℓ)μ(2ℓ)ν
(ℓ^2 +m^2 )^3
(μ↔ν)
(−iZλλ)(− 2 iZ 4 e^2 gμν)
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
1
(ℓ^2 +m^2 )^2
+.... (65.31)
The notation +(μ↔ν) in the second and third lines means that we must
add the same expression with these indices swapped; this is because the
original and swapped versions of each diagram are topologically distinct,
and contribute separately to the vertex function.
As usual, we setZi= 1 +O(e^2 ,λ) in the second through fourth lines.
After using the symmetric-integration identity, along with eqs. (65.13) and
(65.24), we can see that the divergent parts of the third and fourth lines
cancel each other. The first line is easily evaluated with symmetric inte-
gration and eq. (65.13). Then we have

Vμν 4 (0, 0 ,0)/e^2 =− 2 Z 4 gμν+
3 e^2
4 π^2
1
ε
gμν+O(ε^0 ) +... , (65.32)
and so

Z 4 = 1 +
3 e^2
8 π^2
1
ε
+... (65.33)
65: Loop Corrections in Scalar Electrodynamics 393

2
4
1 l
3
1
2
3
4
l
2
3
1
4
l
2
3
1
4
l
1
3
2
4
l
Figure 65.5: The nonvanishing one-loop corrections to the four-scalar ver-
tex in scalar electrodynamics (in Lorenz gauge with vanishing external mo-
menta).

in theMS scheme.
Finally, we have the one-loop corrections to the four-scalar vertex. Once
again, because the tree-level vertex factor,−iZλλ, does not depend on the
external four-momenta, we can set them all to zero. Then, whenever an
internal photon line attaches to an external scalar with a three-point vertex,
the diagram is zero. The remaining diagrams are shown in fig. (65.5).
Even though we have set the external momenta to zero, we stillhave
to keep track of which particle is which, in order to count thediagrams
correctly; thus the external lines are labelled 1 through 4.Lines 1 and 2 have
arrows pointing towards their vertices, and 3 and 4 have arrows pointing
away from their vertices. The symmetry factor for each of thefirst three
diagrams isS= 2; for each of the last two, it isS= 1. The difference arises
because the last two diagrams have the charge arrows pointing in opposite
directions on the two internal propagators, and so these propagators cannot
be exchanged.
It is clear that the first two diagrams will yield identical contributions
to the vertex function (when the external momenta are all zero). Similarly,
except for symmetry factors, the contributions of the last three diagrams
are also identical. Thus we have

iV 4 φ(0, 0 ,0) =−iZλλ
+
(
1
2 +
1
2
)
(− 2 iZ 4 e^2 )^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
gμνPνρ(ℓ)gρσPρμ(ℓ)
(ℓ^2 +m^2 γ)^2

65: Loop Corrections in Scalar Electrodynamics 394

+
(
1
2 + 1 + 1
)
(−iZλλ)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4

1
(ℓ^2 +m^2 )^2
+.... (65.34)
Using the familiar techniques, we find

V 4 φ(0, 0 ,0) =−iZλλ+
3 e^4
2 π^2
1
ε
+
5 λ^2
16 π^2
1
ε
+O(ε^0 ) +... , (65.35)
and so

Zλ= 1 +
(
3 e^4
2 π^2 λ
+
5 λ
16 π^2
)
1
ε
+... (65.36)
in theMS scheme.

Problems
65.1) What conditions should be imposed onVμ 3 (p′,p) andVμν 4 (k,p′,p)
in the OS scheme? (Herekis the incoming four-momentum of the
photon at theμvertex, andp′andpare the four-momenta of the
outgoing and incoming scalars, respectively.)

65.2) Consider a gauge transformatonAμ→Aμ−∂μΓ. Show that there
is a transformation ofφthat leaves the lagrangian of eqs. (65.1–65.4)
invariant if and only ifZ 4 =Z 12 /Z 2.

66: Beta Functions in Quantum Electrodynamics 395

66 Beta Functions in Quantum Electrodynamics (52, 62)
Electrodynamics
Prerequisite: 52, 62
In this section we will compute the beta function for the electromagnetic
couplingein spinor electrodynamics and scalar electrodynamics. We will
also compute the beta function for theφ^4 couplingλin scalar electrody-
namics.
In spinor electrodynamics, the relation between the bare and renormal-
ized couplings is
e 0 =Z 3 −^1 /^2 Z 2 −^1 Z 1 μ ̃ε/^2 e. (66.1)

It is convenient to recast this formula in terms of the fine-structure constant
α=e^2 / 4 πand its bare counterpartα 0 =e^20 / 4 π,

α 0 =Z 3 −^1 Z 2 −^2 Z 12 ̃μεα. (66.2)
From section 62, we have

Z 1 = 1−
α
2 π
1
ε
+O(α^2 ), (66.3)
Z 2 = 1−
α
2 π
1
ε
+O(α^2 ), (66.4)
Z 3 = 1−
2 α
3 π
1
ε
+O(α^2 ), (66.5)
in theMS scheme. Let us write

ln
(
Z 3 −^1 Z 2 −^2 Z 12
)
=
∑∞
n=1
En(α)
εn
. (66.6)
Then we have

lnα 0 =
∑∞
n=1
En(α)
εn
+ lnα+εln ̃μ. (66.7)
From eqs. (66.3–66.5), we get

E 1 (α) =
2 α
3 π
+O(α^2 ). (66.8)
Then, the general analysis of section 28 yields

β(α) =α^2 E 1 ′(α), (66.9)
where the prime denotes differentiation with respect toα. Thus we find

β(α) =
2 α^2
3 π
+O(α^3 ) (66.10)
66: Beta Functions in Quantum Electrodynamics 396

in spinor electrodynamics, We can, if we like, restate this in terms ofeas

β(e) =
e^3
12 π^2
+O(e^5 ). (66.11)
To go from eq. (66.10) to eq. (66.11), we useα=e^2 / 4 πand ̇α=ee/ ̇ 2 π,
where the dot denotesd/dlnμ.
The most important feature of either eq. (66.10) or eq. (66.11) is that
the beta function is positive: the electromagnetic coupling in spinor elec-
trodynamics gets stronger at high energies, and weaker at low energies.
It is easy to generalize eqs. (66.10) and (66.11) to the case ofNDirac
fields with electric chargesQie. There is now a factor ofZ 2 ifor each field,
and ofZ 1 ifor each interaction. These are found by replacingαin eqs. (66.3)
and (66.4) withQ^2 iα. Then we findZ 1 i/Z 2 i= 1 +O(α^2 ), so that this ratio
is universal, at least throughO(α). In fact, as we will see in section 67,
Z 1 i/Z 2 iis always exactly equal to one, and so it always cancels in eq.(66.6).
As forZ 3 , now each Dirac field contributes separately to the fermion loop
in the photon self-energy, and so we should replace∑ αin eq. (66.5) with

iQ^2 iα. Thus we find that the generalization of eq. (66.11) is
β(e) =
∑N
i=1Q^2 i
12 π^2
e^3 +O(e^5 ). (66.12)
Now we turn to scalar electrodynamics. (Prerequisite: 65.) The rela-
tions between the bare and renormalized couplings are

e 0 =Z 3 −^1 /^2 Zφ−^1 Z 1 μ ̃ε/^2 e. (66.13)
e^20 =Z 3 −^2 Zφ−^2 Z 4 μ ̃εe^2. (66.14)
λ 0 =Zφ−^2 Zλμ ̃ελ. (66.15)
We have two different relations betweeneande 0 , coming from the two
types of vertices. We can guess (and will demonstrate in section 67) that
these two renormalizations must work out to give the same answer. Indeed,
from section 65, we have

Z 1 = 1 +
3 e^2
8 π^2
1
ε
+... , (66.16)
Z 2 = 1 +
3 e^2
8 π^2
1
ε
+... , (66.17)
Z 3 = 1−
e^2
24 π^2
1
ε
+... , (66.18)
66: Beta Functions in Quantum Electrodynamics 397

Z 4 = 1 +
3 e^2
8 π^2
1
ε
+... , (66.19)
Zλ= 1 +
(
3 e^4
2 π^2 λ
+
5 λ
16 π^2
)
1
ε
+... , (66.20)
in Lorenz gauge in theMS scheme; the ellipses stand for higher powers of
e^2 and/orλ. We see thatZ 1 =Z 2 =Z 4 , at least throughO(e^2 ,λ). The
correct guess is that this is true exactly. Thus eqs. (66.13)and (66.14) both
collapse toe 0 =Z 3 −^1 /^2 e, just as in spinor electrodynamics.
Thus we can write

ln
(
Z 3 −^1 /^2
)
=
∑∞
n=1
En(e,λ)
εn
, (66.21)
ln
(
Z 2 −^2 Zλ
)
=
∑∞
n=1
Ln(e,λ)
εn
. (66.22)
Then we have

lne 0 =
∑∞
n=1
En(e,λ)
εn
+ lne+^12 eln ̃μ , (66.23)
lnλ 0 =
∑∞
n=1
Ln(e,λ)
εn
+ lnλ+eln ̃μ. (66.24)
Using eqs. (66.17), (66.18) and (66.20), we have

E 1 (e,λ) =
e^2
24 π^2
+... , (66.25)
L 1 (e,λ) =
1
16 π^2
(
5 λ+ 24e^4 /λ− 12 e^2
)
+... , (66.26)
Now applying the general analysis of section 52 yields

βe(e,λ) =
e^3
48 π^2
+... , (66.27)
βλ(e,λ) =
1
16 π^2
(
5 λ^2 − 6 λe^2 + 24e^4
)
+.... (66.28)
Both right-hand sides are strictly positive, and so botheandλbecome
large at high energies, and small at low energies.
Generalizing eq. (66.25) to the case of several complex scalar fields with
chargesQieworks in the same way as it does in spinor electrodynamics.

66: Beta Functions in Quantum Electrodynamics 398

For a theory with both Dirac fields and complex scalar fields, the one-loop
contributions toZ 3 simply add, and so the beta function foreis

βe(e,λ) =
1
12 π^2
(∑
ΨQ^2 Ψ+
1
4
∑
φQ^2 φ
)
e^3 +.... (66.29)
Problems
66.1) Compute the one-loop contributions to the anomalous dimensions of
m, Ψ, andAμin spinor electrodynamics in Feynman gauge.

66.2) Compute the one-loop contributions to the anomalous dimensions of
m,φ, andAμin scalar electrodynamics in Lorenz gauge.

66.3) Use the results of problem 62.2 to compute the anomalous dimension
ofmand the beta function forein spinor electrodynamics in Rξ
gauge. You should find that the results are independent ofξ.

66.4)The value of α(MW).The solution of eq. (66.12) is

1
α(MW)
=
1
α(μ)
−
2
3 π
∑
i
Q^2 iln(MW/μ), (66.30)
where the sum is over all quarks and leptons (each color of quark
counts separately), and we have chosen theW±boson massMWas
a reference scale. We can define a different renormalization scheme,
modified decoupling subtractionorDS, where we imagine integrating
out a field when μis below its mass. In this scheme, eq. (66.30)
becomes
1
α(MW)
=
1
α(μ)
−
2
3 π
∑
i
Q^2 iln[MW/min(mi,μ)], (66.31)
where the sum is now over all quarks and leptons with mass lessthan
MW. Forμ < me, theDS scheme coincides with the OS scheme, and
we have
1
α(MW)
=
1
α
−
2
3 π
∑
i
Q^2 iln(MW/mi), (66.32)
whereα= 1/ 137 .036 is the fine-structure constant in the OS scheme.
Usingmu=md=ms∼300 MeV for the light quark masses (because
quarks should be replaced by hadrons at lower energies), andother
quark and lepton masses from sections 83 and 88, computeα(MW).
67: Ward Identities in Quantum Electrodynamics I 399

67 Ward Identities in Quantum Electrodynamics I (22, 59)
Electrodynamics I
Prerequisite: 22, 59
In section 59, we assumed that scattering amplitudes would be gauge in-
variant, in the sense that they would be unchanged if we replaced any
photon polarization vectorεμ withεμ+ckμ, wherekμ is the photon’s
four-momentum andcis an arbitrary constant. Thus, if we write a scat-
tering amplitudeT for a process that includes an external photon with
four-momentumkμas
T =εμMμ, (67.1)

then we should have
kμMμ= 0. (67.2)

In this section, we will use the Ward identity for the electromagnetic current
to prove eq. (67.2).
We begin by recalling the LSZ formula for scalar fields,

〈f|i〉=i
∫
d^4 x 1 e−ik^1 x^1 (−∂^21 +m^2 )...〈 0 |Tφ(x 1 )...| 0 〉. (67.3)
We have treated all external particles as outgoing; an incoming particle has
k^0 i<0. We can rewrite eq. (67.3) as

〈f|i〉= lim
k^2 i→−m^2
(k 12 +m^2 )...〈 0 |T ̃φ(k 1 )...| 0 〉. (67.4)
Here ̃φ(k) =i

∫
d^4 xe−ikxφ(x) is the field in momentum space (with an
extra factor ofi), and we do not fixk^2 =−m^2.
We know that the right-hand side of eq. (67.4) must include anoverall
energy-momentum delta function, so let us write

〈 0 |T ̃φ(k 1 )...| 0 〉= (2π)^4 δ^4 (
∑
iki)F(k
2
i,ki·kj), (67.5)
whereF(ki^2 ,ki·kj) is a function of the Lorentz scalarsk^2 iandki·kj. Then,
since
〈f|i〉=i(2π)^4 δ^4 (

∑
iki)T , (67.6)
eq. (67.4) tells us thatFshould have a multivariable pole as eachk^2 i ap-
proaches −m^2 , and that iT is the residue of this pole. That is, near
k^2 i=−m^2 ,Ftakes the form

F(k^2 i,ki·kj) =
iT
(k^21 +m^2 )...(kn^2 +m^2 )
+ nonsingular. (67.7)
67: Ward Identities in Quantum Electrodynamics I 400

The key point is this: contributions toFthat donothave this multivariable
pole donotcontribute toT.
We have framed this discussion in terms of scalar fields in order to keep
the notation as simple as possible, but the general point holds for fields of
any spin.
In section 22, we analyzed how various classical field equations apply
to quantum correlation functions. For example, we derived theSchwinger-
Dyson equations

〈 0 |T
δS
δφa(x)
φa 1 (x 1 )...φan(xn)| 0 〉
=i
∑n
j=1
〈 0 |Tφa 1 (x 1 )...δaajδ^4 (x−xj)...φan(xn)| 0 〉. (67.8)
Here we have usedφa(x) to denote any kind of field, not necessarily a
scalar field, carrying any kind of index or indices. The classical equation
of motion for the fieldφa(x) isδS/δφa(x) = 0. Thus, eq. (67.8) tells us
that the classical equation of motion holds for a field insidea quantum
correlation function, as long as its spacetime argument andindices do not
match up exactly with those of any other field in the correlation function.
These matches, which constitute the right-hand side of eq. (67.8), are called
contact terms.
Suppose we have a correlation function that, for whatever reason, in-
cludes a contact term with a factor of, say, δ^4 (x 1 −x 2 ). After Fourier-
transforming to momentum space, this contact term is a function ofk 1 +k 2 ,
but is independent ofk 1 −k 2 ; hence it cannot take the form of the singular
term in eq. (67.7). Therefore,contact terms in a correlation functionFdo
not contribute to the scattering amplitudeT.
Now let us consider a scattering process in quantum electrodyamics that
involves an external photon with four-momentumk. In Lorenz gauge (the
simplest for this analysis), the LSZ formula reads

〈f|i〉=iεμ
∫
d^4 xe−ikx(−∂^2 )...〈 0 |TAμ(x)...| 0 〉, (67.9)
and the classical equation of motion forAμis

−Z 3 ∂^2 Aμ=
∂L
∂Aμ
. (67.10)
In spinor electrodynamics, the right-hand side of eq. (67.10) isZ 1 jμ, where
jμis the electromagnetic current. (This is also true for scalar electrodynam-
ics ifZ 4 =Z 12 /Z 2 ; we saw in problem 65.2 that this condition is necessary

67: Ward Identities in Quantum Electrodynamics I 401

for gauge invariance.) We therefore have

〈f|i〉=iZ 3 −^1 Z 1 εμ
∫
d^4 xe−ikx...
[
〈 0 |Tjμ(x)...| 0 〉+ contact terms
]
.
(67.11)
The contact terms arise because, as we saw in eq. (67.8), the classical equa-
tions of motion hold inside quantum correlation functions only up to contact
terms. However, the contact terms cannot generate singularities in thek^2 ’s
of the other particles, and so they do not contribute to the left-hand side.
(Remember that, for each of the other particles, there is still an appropriate
wave operator, such as the Klein-Gordon wave operator for a scalar, acting
on the correlation function. These wave operators kill any term that does
not have an appropriate singularity.)
Now let us try replacingεμin eq. (67.11) withkμ. We are attempting
to prove that the result is zero, and we are almost there. We can write the
factor ofikμas−∂μacting on thee−ikx, and then we can integrate by parts
to get∂μacting on the correlation function. (Strictly speaking, weneed a
wave packet for the external photon to kill surface terms.) Then we have
∂μ〈 0 |Tjμ(x)...| 0 〉on the right-hand side. Now we use another result from
section 22, namely that a Noether current for an exact symmetry obeys
∂μjμ= 0 classically, and

∂μ〈 0 |Tjμ(x)...| 0 〉= contact terms (67.12)
quantum mechanically; this is the Ward (or Ward-Takahashi) identity.
But once again, the contact terms do not have the right singularities to
contribute to〈f|i〉. Thus we conclude that〈f|i〉vanishes if we replace an
external photon’s polarization vectorεμwith its four-momentumkμ, quo
erat demonstratum.

Reference Notes
Diagrammatic proofs of the Ward identity in spinor electrodynamics can
be found inPeskin & SchroederandZee.

Problems
67.1) Show explicitly that the tree-levele ̃+ ̃e−→γγscattering amplitude
in scalar electrodynamics,

T =−e^2
[
4(k 1 ·ε 1 ′)(k 2 ·ε 2 ′)
m^2 −t
+
4(k 1 ·ε 2 ′)(k 2 ·ε 1 ′)
m^2 −u
+ 2(ε 1 ′·ε 2 ′)
]
,
vanishes ifεμ 1 ′is replaced withk′ 1 μ.
67: Ward Identities in Quantum Electrodynamics I 402

67.2) Show explicitly that the tree-levele+e−→γγscattering amplitude
in spinor electrodynamics,

T =e^2 v 2
[
/ε 2 ′
(
−p/ 1 + /k′ 1 +m
m^2 −t
)
/ε 1 ′+ /ε 1 ′
(
−p/ 1 + /k′ 2 +m
m^2 −u
)
/ε 2 ′
]
u 1 ,
vanishes ifεμ 1 ′is replaced withk′ 1 μ.
68: Ward Identities in Quantum Electrodynamics II 403

68 Ward Identities in Quantum Electrodynamics II (63, 67)
Electrodynamics II
Prerequisite: 63, 67
In this section, we will show thatZ 1 =Z 2 in spinor electrodynamics, and
thatZ 1 =Z 2 =Z 4 in scalar electrodyanmics (in the OS andMS renormal-
ization schemes).
Let us specialize to the case of spinor electrodynamics witha single
Dirac field, and consider the correlation function

Cαβμ(k,p′,p)≡iZ 1
∫
d^4 xd^4 y d^4 z eikx−ip
′y+ipz
〈 0 |Tjμ(x)Ψα(y)Ψβ(z)| 0 〉,
(68.1)
wherejμ=eΨγμΨ is the electromagnetic current. As we saw in section
67, includingZ 1 jμ(x) inside a correlation function adds a vertex for an
external photon; the factor ofZ 1 provides the necessary renormalization of
this vertex. The explicit fermion fields on the right-hand side of eq. (68.1)
combine with the fermion fields in the current to generate propagators.
Thus we have

Cαβμ(k,p′,p) = (2π)^4 δ^4 (k+p−p′)
[
1
iS ̃(p
′)iVμ(p′,p) 1
i ̃S(p)
]
αβ
, (68.2)
whereS ̃(p) is the exact fermion propagator, andVμ(p′,p) is the exact 1PI
photon–fermion–fermion vertex function.
Now let us considerkμCμαβ(k,p′,p). Using eq. (68.1), we can write the
factor ofikμon the right-hand side as∂μacting oneikx, and then integrate
by parts to get−∂μacting onjμ(x). (Strictly speaking, we need a wave
packet for the external photon to kill surface terms.) Thus we have

kμCαβμ(k,p′,p) =−
∫
d^4 xd^4 y d^4 z eikx−ip
′y+ipz
∂μ〈 0 |Tjμ(x)Ψα(y)Ψβ(z)| 0 〉.
(68.3)
Now we use the Ward identity from section 22, which in generalreads

−∂μ〈 0 |TJμ(x)φa 1 (x 1 )...φan(xn)| 0 〉
=i
∑n
j=1
〈 0 |Tφa 1 (x 1 )...δφaj(x)δ^4 (x−xj)...φan(xn)| 0 〉. (68.4)
Hereδφa(x) is the change in a fieldφa(x) under an infinitesimal transfor-
mation that leaves the action invariant, and

Jμ=
∂L
∂(∂μφa)
δφa (68.5)
68: Ward Identities in Quantum Electrodynamics II 404

is the corresponding Noether current. In the case of spinor electrodynamics,

δΨ(x) =−ieΨ(x),
δΨ(x) = +ieΨ(x), (68.6)
where we have dropped an infinitesimal parameter on the right-hand sides,
but included a factor of the electron chargee. Using∂L/∂(∂μΨ) =iZ 2 Ψγμ
and∂L/∂(∂μΨ) = 0 we find that, with these conventions, the Noether
current isJμ=Z 2 eΨγμΨ =Z 2 jμ. Thus the Ward identity becomes

−Z 2 ∂μ〈 0 |Tjμ(x)Ψα(y)Ψβ(z)| 0 〉= +eδ^4 (x−y)〈 0 |TΨα(y)Ψβ(z)| 0 〉
−eδ^4 (x−z)〈 0 |TΨα(y)Ψβ(z)| 0 〉.(68.7)
Recall that

〈 0 |TΨα(y)Ψβ(z)| 0 〉=
1
i
∫ d (^4) q
(2π)^4
eiq(y−z)S ̃(q)αβ. (68.8)
Using eqs. (68.7) and (68.8) in eq. (68.3), and carrying out the coordinate
integrals, we get
kμCαβμ(k,p′,p) =−iZ− 21 Z 1 (2π)^4 δ^4 (k+p−p′)
[
eS ̃(p)−e ̃S(p′)
]
αβ

. (68.9)
On the other hand, from eq. (68.2) we have

kμCαβμ(k,p′,p) =−i(2π)^4 δ^4 (k+p−p′)
[
S ̃(p′)kμVμ(p′,p) ̃S(p)
]
αβ
. (68.10)
Comparing eqs. (68.9) and (68.10) shows that

(p′−p)μ ̃S(p′)Vμ(p′,p) ̃S(p) =Z 2 −^1 Z 1 e
[
̃S(p)− ̃S(p′)
]
, (68.11)
where we have dropped the spin indices. We can simplify eq. (68.11) by
multiplying on the left byS ̃(p′)−^1 , and on the right by ̃S(p)−^1 , to get

(p′−p)μVμ(p′,p) =Z 2 −^1 Z 1 e
[
S ̃(p′)−^1 − ̃S(p)−^1
]
. (68.12)

Thus we find a relation between the exact photon–fermion–fermion vertex
functionVμ(p′,p) and the exact fermion propagator ̃S(p).
Since bothS ̃(p) andVμ(p′,p) are finite, eq. (68.12) implies thatZ 1 /Z 2
must be finite as well. In theMS scheme (where all corrections toZi= 1
are divergent), this immediately implies that

Z 1 =Z 2. (68.13)
68: Ward Identities in Quantum Electrodynamics II 405

In the OS scheme, we recall that near the on-shell pointp^2 =p′^2 =−m^2
and (p′−p)^2 = 0 we have ̃S(p) = /p+mandVμ(p′,p) =eγμ. Plugging
these expressions into eq. (68.12) then yieldsZ 1 =Z 2 for the OS scheme.
To better understand this result, we note that when Z 1 = Z 2 , we
can combine the fermion kinetic termiZ 2 Ψ/∂Ψ and the interaction term
Z 1 eΨ /AΨ intoiZ 2 Ψ /DΨ, whereDμ=∂μ−ieAμis the covariant derivative.
Recall that it isDμthat has a simple gauge transformation, and so we
might expect the lagrangian, written in terms of renormalized fields, to
include∂μandAμonly in the combinationDμ. It is still necessary to go
through the analysis that led to eq. (68.12), however, because quantization
requires fixing a gauge, and this renders suspect any naive arguments based
on gauge invariance. Still, in this case, those arguments yield the correct
result.
We can make a similar analysis in scalar electrodynamics. Weleave the
details to the problems.

Reference Notes
BRST symmetry(see section 74) can be used to derive the Ward identities;
seeRamond I.

Problems
68.1) Consider the current correlation function〈 0 |Tjμ(x)jν(y)| 0 〉in spinor
electrodynamics.
a) Show that its Fourier transform is proportional to

Πμν(k) + Πμρ(k)∆ ̃ρσ(k)Πσν(k) +.... (68.14)
b) Use this to prove that Πμν(k) is transverse:kμΠμν(k) = 0.
68.2) Verify that eq. (68.12) holds at the one-loop level in any renormaliza-
tion scheme withZ 1 =Z 2.

68.3)Scalar electrodynamics. (Prerequisite: 65.)

a) Consider the Fourier transform of〈 0 |TJμ(x)φ(y)φ†(z)| 0 〉, where
Jμ=−ieZ 2 [φ†∂μφ−(∂μφ†)φ]− 2 Z 1 e^2 Aμφ†φ (68.15)
is the Noether current. You may assume thatZ 4 =Z 12 /Z 2 (which is
necessary for gauge invariance). Show that
(p′−p)μV 3 μ(p′,p) =Z 2 −^1 Z 1 e
[
∆ ̃(p′)−^1 −∆ ̃(p)−^1
]
, (68.16)
68: Ward Identities in Quantum Electrodynamics II 406

whereVμ 3 (p′,p) is the exact scalar-scalar-photon vertex function, and
∆ ̃(p) is the exact scalar propagator.
b) Use this result to show thatZ 1 =Z 2 in both theMS and OS
renormalization schemes.
c) Consider the Fourier transform of 〈 0 |TJμ(x)Aν(w)φ(y)φ†(z)| 0 〉.
Show that
kμVμν 4 (k,p′,p) =Z 1 −^1 Z 4 e
[
Vν 3 (p′−k,p)−Vν 3 (p′,p+k)
]
, (68.17)
whereVμν 4 (k,p′,p) is the exact scalar-scalar-photon-photon vertex
function, withk the incoming momentum of the photon at theμ
vertex.
69: Nonabelian Gauge Theory 407

69 Nonabelian Gauge Theory (24, 58)
Prerequisite: 24, 58
Consider a lagrangian withNscalar or spinor fieldsφi(x) that is invariant
under a continuous SU(N) or SO(N) symmetry,

φi(x)→Uijφj(x), (69.1)
whereUijis anN×Nspecial unitary matrix in the case of SU(N), or an
N×N special orthogonal matrix in the case of SO(N). (Special means
that the determinant ofU is one.) Eq. (69.1) is called aglobalsymmetry
transformation, because the matrixU does not depend on the spacetime
labelx.
In section 58, we saw that quantum electrodynamics could be under-
stood as having alocal U(1) symmetry,

φ(x)→U(x)φ(x), (69.2)
whereU(x) = exp[−ieΓ(x)] can be thought of as a 1×1 unitary matrix
thatdoesdepend on the spacetime labelx. Eq. (69.2) can be a symmetry
of the lagrangian only if we include aU(1) gauge fieldAμ(x), and promote
ordinary derivatives∂μofφ(x) to covariant derivativesDμ=∂μ−ieAμ.
Under the transformation of eq. (69.2), we have

Dμ→U(x)DμU†(x). (69.3)
With this transformation rule, a scalar kinetic term like−(Dμφ)†Dμφ, or a
fermion kinetic term likeiΨ /DΨ, is invariant, as are mass terms likem^2 φ†φ
andmΨΨ. We call eq. (69.3) agauge transformation, and say that the
lagrangian isgauge invariant.
Eq. (69.3) implies that the gauge field transforms as

Aμ(x)→U(x)Aμ(x)U†(x) +ieU(x)∂μU†(x). (69.4)
If we useU(x) = exp[−ieΓ(x)], then eq. (69.4) simplifies to

Aμ(x)→Aμ(x)−∂μΓ(x), (69.5)
which is what we originally had in section 54.
We can now easily generalize this construction of U(1) gaugetheory
to SU(N) or SO(N). (We will consider other possibilities later.) To be
concrete, let us consider SU(N). Recall from section 24 that we can write
an infinitesimal SU(N) transformation as

Ujk(x) =δjk−igθa(x)(Ta)jk+O(θ^2 ), (69.6)
69: Nonabelian Gauge Theory 408

where we have inserted a coupling constantgfor later convenience. The
indicesj andkrun from 1 toN, the indexaruns from 1 toN^2 −1 (and
is implicitly summed), and thegenerator matrices Taare hermitian and
traceless. (These properties ofTafollow immediately from the special uni-
tarity ofU.) The generator matrices obey commutation relations of the
form
[Ta,Tb] =ifabcTc, (69.7)

where the real numerical factorsfabcare called thestructure coefficientsof
the group. Iffabcdoes not vanish, the group isnonabelian.
We can choose the generator matrices so that they obey the normaliza-
tion condition
Tr(TaTb) =^12 δab; (69.8)

then eqs. (69.7) and (69.8) can be used to show thatfabc is completely
antisymmetric. For SU(2), we haveTa=^12 σa, whereσais a Pauli matrix,
andfabc=εabc, whereεabcis the completely antisymmetric Levi-Civita
symbol.
Now we define an SU(N) gauge field Aμ(x) as a traceless hermitian
N×Nmatrix of fields with the gauge transformation property

Aμ(x)→U(x)Aμ(x)U†(x) +giU(x)∂μU†(x). (69.9)
Note that this is identical to eq. (69.4), except that nowU(x) is a spe-
cial unitary matrix (rather than a phase factor), andAμ(x) is a traceless
hermitian matrix (rather than a real number). (Also, the electromagnetic
couplingehas been replaced byg.) We can writeU(x) in terms of the
generator matrices as

U(x) = exp[−igΓa(x)Ta], (69.10)
where the real parameters Γa(x) are no longer infinitesimal.
The covariant derivative is

Dμ=∂μ−igAμ(x), (69.11)
where there is an understoodN×Nidentity matrix multiplying∂μ. Acting
on the set ofN fields φi(x) that transform according to eq. (69.2), the
covariant derivative can be written more explicitly as

(Dμφ)j(x) =∂μφj(x)−igAμ(x)jkφk(x), (69.12)
with an understood sum overk. The covariant derivative transforms ac-
cording to eq. (69.3). Replacing all ordinary derivatives inLwith covariant

69: Nonabelian Gauge Theory 409

derivatives rendersLgauge invariant (assuming, of course, thatLoriginally
had a global SU(N) symmetry).
We still need a kinetic term forAμ(x). Let us define thefield strength

Fμν(x)≡gi[Dμ,Dν] (69.13)
=∂μAν−∂νAμ−ig[Aμ,Aν]. (69.14)
BecauseAμis a matrix, the final term in eq. (69.14) does not vanish, as
it does in U(1) gauge theory. Eqs. (69.3) and (69.13) imply that, under a
gauge transformation,

Fμν(x)→U(x)Fμν(x)U†(x). (69.15)
Therefore,
Lkin=−^12 Tr(FμνFμν) (69.16)

is gauge invariant, and can serve as a kinetic term for the SU(N) gauge
field. (Note, however, that the field strength itself isnot gauge invariant,
in contrast to the situation in U(1) gauge theory.)
Since we have takenAμ(x) to be hermitian and traceless, we can expand
it in terms of the generator matrices:

Aμ(x) =Aaμ(x)Ta. (69.17)
Then we can use eq. (69.8) to invert eq. (69.17):

Aaμ(x) = 2 TrAμ(x)Ta. (69.18)
Similarly, we have

Fμν(x) =FμνaTa, (69.19)
Fμνa(x) = 2 TrFμνTa. (69.20)
Using eq. (69.19) in eq. (69.14), we get

FμνcTc= (∂μAcν−∂νAcμ)Tc−igAaμAbν[Ta,Tb]
= (∂μAcν−∂νAcμ+gfabcAaμAbν)Tc. (69.21)
Then using eqs. (69.20) and (69.8) yields

Fμνc =∂μAcν−∂νAcμ+gfabcAaμAbν. (69.22)
Also, using eqs. (69.19) and (69.8) in eq. (69.16), we get

Lkin=−^14 FcμνFμνc. (69.23)
69: Nonabelian Gauge Theory 410

From eq. (69.22), we see thatLkinincludes interactions among the gauge
fields. A theory of this type, with nonzerofabc, is callednonabelian gauge
theoryorYang–Mills theory.
Everything we have just said about SU(N) also goes through for SO(N),
withunitary replaced byorthogonal, andtraceless replaced byantisym-
metric. There is also another class of compact nonabelian groups called
Sp(2N), and five exceptional compact groups: G(2), F(4), E(6), E(7), and
E(8). Compact means that Tr(TaTb) is a positive definite matrix. Non-
abelian gauge theory must be based on a compact group, because otherwise
some of the terms inLkinwould have the wrong sign, leading to a hamil-
tonian that is unbounded below.
As a specific example, let us considerquantum chromodynamics, or
QCD, which is based on the gauge group SU(3). There are several Dirac
fields corresponding toquarks. Each quark comes in threecolors; these
are the values of the SU(3) index. (These colors have nothingto do with
ordinary color.) There are also sixflavors: up, down, strange, charm,
bottom (or beauty) and top (or truth). Thus we consider the Dirac field
ΨiI(x), whereiis the color index andIis the flavor index. The lagrangian
is
L=iΨiID/ijΨjI−mIΨIΨI−^12 Tr(FμνFμν), (69.24)

where all indices are summed. The different quark flavors havedifferent
masses, ranging from a few MeV for the up and down quarks to 178GeV
for the top quark. (The quarks also have electric charges: +^23 |e|for theu,
c, andtquarks, and−^13 |e|for thed,s, andbquarks. For now, however, we
omit the appropriate coupling to the electromagnetic field.) The covariant
derivative in eq. (69.24) is

(Dμ)ij=δij∂μ−igAaμTija. (69.25)
The indexaonAaμruns from 1 to 8, and the corresponding massless spin-
one particles are the eightgluons.
In a nonabelian gauge theory in general, we can consider scalar or spinor
fields in differentrepresentationsof the group. A representation of a com-
pact nonabelian group is a set of finite-dimensional hermitian matricesTRa
(the R is part of the name, not an index) that obey that same commuta-
tion relations as the original generator matricesTa. Given such a set of
D(R)×D(R) matrices (whereD(R) is thedimension of the representa-
tion), and a fieldφ(x) withD(R) components, we can write its covariant
derivative asDμ=∂μ−igAaμTRa, with an understoodD(R)×D(R) identity
matrix multiplying∂μ. Under a gauge transformation,φ(x)→UR(x)φ(x),
whereUR(x) is given by eq. (69.10) withTa replaced byTRa. The theory
will be gauge invariant provided that the transformation rule forAaμis in-

69: Nonabelian Gauge Theory 411

depedent of the representation used in eq. (69.9); we show inproblem 69.1
that it is.
We will not need to know a lot of representation theory, but wecollect
some useful facts in the next section.

Problems
69.1) Show that eq. (69.9) implies a transformation rule forAaμthat is in-
dependent of the representation used in eq. (69.9). Hint: consider an
infinitesimal transformation.

69.2) Show that [TaTa,Tb] = 0.

70: Group Representations 412

70 Group Representations (69)
Prerequisite: 69
Given the structure coefficientsfabcof a compact nonabelian group, arep-
resentation of that group is specified by a set ofD(R)×D(R) traceless
hermitian matricesTRa(the R is part of the name, not an index) that obey
that same commutation relations as the original generatorsmatricesTa,
namely
[TRa,TRb] =ifabcTRc. (70.1)

The numberD(R) is thedimension of the representation. The original
Ta’s correspond to thefundamentalordefiningrepresentation.
Consider taking the complex conjugate of the commutation relations,
eq. (70.1). Since the structure coefficients are real, we see that the matrices
−(TRa)∗also obey these commutation relations. If−(TRa)∗=TRa, or if we can
find a unitary transformationTRa→U−^1 TRaUthat makes−(TRa)∗=TRafor
everya, then the representation R isreal. If such a unitary transformation
does not exist, but we can find a unitary matrixV 6 =Isuch that−(TRa)∗=
V−^1 TRaV for everya, then the representation R ispseudoreal. If such a
unitary matrix also does not exist, then the representationR iscomplex.
In this case, thecomplex conjugate representationR is specified by

TRa=−(TRa)∗. (70.2)
One way to prove that a representation is complex is to show that
at least one generator matrixTRa (or a real linear combination of them)
has eigenvalues that do not come in plus-minus pairs. This isthe case
for the fundamental representation of SU(N) withN ≥3. For SU(2),
the fundamental representation is pseudoreal, because −(^12 σa)∗ 6 =^12 σa,
but−(^12 σa)∗ =V−^1 (^12 σa)V withV =σ 2. For SO(N), the fundamental
representation is real, because the generator matrices areantisymmetric,
and every antisymmetric hermitian matrix is equal to minus its complex
conjugate.
An important representation for any compact nonabelian group is the
adjoint representationA. This is given by

(TAa)bc=−ifabc. (70.3)
Becausefabcis real and completely antisymmetric,TAais manifestly her-
mitian, and also satisfies eq. (70.2); thus the adjoint representation is real.
The dimension of the adjoint representationD(A) is equal to the number
of generators of the group; this number is also called the dimension of the
group.

70: Group Representations 413

To see that theTAa’s satisfy the commutation relations, we use theJacobi
identity
fabdfdce+fbcdfdae+fcadfdbe= 0, (70.4)

which holds for the structure coefficients of any group. To prove the Jacobi
identity, we note that

TrTe
(
[[Ta,Tb],Tc] + [[Tb,Tc],Ta] + [[Tc,Ta],Tb]
)
= 0, (70.5)
where theTa’s are the original generator matrices. That the left-hand
side of eq. (70.5) vanishes can be seen by writing out all the commutators
as matrix products, and noting that they cancel in pairs. Employing the
commutation relations twice in each term, followed by

Tr(TaTb) =^12 δab, (70.6)
ultimately yields eq. (70.4). Then, using the antisymmetryof the structure
coefficients, inserting some judicious factors ofi, and moving the last term
of eq. (70.4) to the right-hand side, we can rewrite it as

(−ifabd)(−ifcde)−(−ifcbd)(−ifade) =ifacd(−ifdbe). (70.7)
Now we use eq. (70.3) in eq. (70.7) to get

(TAa)bd(TAc)de−(TAc)bd(TAa)de=ifacd(TAd)be, (70.8)
or equivalently [TAa,TAc] =ifacdTAd. Thus theTAa’s satisfy the appropriate
commutation relations.
Two related numbers usefully characterize a representation: theindex
T(R) and thequadratic CasimirC(R). The index is defined via

Tr(TRaTRb) =T(R)δab. (70.9)
Next we recall from problem 69.2 that the matrixTRaTRa commutes with
every generator, and so must be a number times the identity matrix; this
number is the quadratic CasimirC(R). It is easy to show that

T(R)D(A) =C(R)D(R). (70.10)
With the standard normalization conventions for the generators, we have
T(N) =^12 for the fundamental representation of SU(N) andT(N) = 2 for
the fundamental representation of SO(N). We show in problem 70.2 that
T(A) =Nfor the adjoint representation of SU(N), and in problem 70.3
thatT(A) = 2N−4 for the adjoint representation of SO(N).
A representation R isreducibleif there is a unitary transformationTRa→
U−^1 TRaUthat puts all the nonzero entries into the same diagonal blocks for

70: Group Representations 414

eacha; otherwise it isirreducible. Consider a reducible representation R
whose generators can be put into (for example) two blocks, with the blocks
forming the generators of the irreducible representationsR 1 and R 2. Then
R is thedirect sumrepresentation R = R 1 ⊕R 2 , and we have

D(R 1 ⊕R 2 ) =D(R 1 ) +D(R 2 ), (70.11)
T(R 1 ⊕R 2 ) =T(R 1 ) +T(R 2 ). (70.12)
Suppose we have a fieldφiI(x) that carries two group indices, one for
the representation R 1 and one for the representation R 2 , denoted byiand
Irespectively. This field is in thedirect product representation R 1 ⊗R 2.
The corresponding generator matrix is

(TRa 1 ⊗R 2 )iI,jJ= (TRa 1 )ijδIJ+δij(TRa 2 )IJ, (70.13)
whereiandI together constitute the row index, andj andJ together
constitute the column index. We then have

D(R 1 ⊗R 2 ) =D(R 1 )D(R 2 ), (70.14)
T(R 1 ⊗R 2 ) =T(R 1 )D(R 2 ) +D(R 1 )T(R 2 ). (70.15)
To get eq. (70.15), we need to use the fact that the generator matrices are
traceless, (TRa)ii= 0.
At this point it is helpful to introduce a slightly more refined notation for
the indices of a complex representation. Consider a fieldφin the complex
representation R. We will adopt the convention that such a field carries
a “down” index: φi, wherei = 1, 2 ,...,D(R). Hermitian conjugation
changes the representation from R toR, and we will adopt the convention
that this also raises the index on the field,

(φi)†=φ†i. (70.16)
Thus a down index corresponds to the representation R, and anup index to
R. Indices can be contracted only if one is up and one is down. Generator
matrices for R are then written with the first index down and the second
index up: (TRa)ij. An infinitesimal group transformation ofφitakes the
form

φi→(1−iθaTRa)ijφj
=φi−iθa(TRa)ijφj. (70.17)
The generator matrices forR are then given by

(TRa)ij=−(TRa)ji, (70.18)
70: Group Representations 415

where we have used the hermiticity to trade complex conjugation for trans-
position of the indices. An infinitesimal group transformation ofφ†itakes
the form

φ†i→(1−iθaTRa)ijφ†j
=φ†i−iθa(TRa)ijφ†j
=φ†i+iθa(TRa)jiφ†j, (70.19)
where we used eq. (70.18) to get the last line. Note that eqs. (70.17) and
(70.19) together imply thatφ†iφiis invariant, as expected.
Consider the Kronecker delta symbol with one index down and one up:
δij. Under a group transformation, we have

δij→(1 +iθaTRa)ik(1 +iθaTRa)jlδkl
= (1 +iθaTRa)ikδkl(1−iθaTRa)lj
=δij+O(θ^2 ). (70.20)
Eq. (70.20) shows thatδij is aninvariant symbolof the group. This exis-
tence of this invariant symbol, which carries one index for Rand one for
R, tells us that the product of the representations R andR must contain
thesingletrepresentation 1, specified byT 1 a= 0. We therefore can write

R⊗R = 1⊕.... (70.21)
The generator matrix (TRa)ij, which carries one index for R, one forR,
and one for the adjoint representation A, is also an invariant symbol. To see
this, we make a simultaneous infinitesimal group transformation on each of
these indices,

(TRb)ij →(1−iθaTRa)ik(1−iθaTRa)jl(1−iθaTAa)bc(TRc)kl
= (TRb)ij−iθa[(TRa)ik(TRb)kj+ (TRa)jl(TRb)il+ (TAa)bc(TRc)ij]
+O(θ^2 ). (70.22)
The factor in square brackets should vanish if (as we claim) the generator
matrix is an invariant symbol. Using eqs. (70.3) and (70.18), we have

[...] = (TRa)ik(TRb)kj−(TRa)lj(TRb)il−ifabc(TRc)ij
= (TRaTRb)ij−(TRbTRa)ij−ifabc(TRc)ij
= 0, (70.23)
70: Group Representations 416

where the last line follows from the commutation relations. The fact that
(TRa)ijis an invariant symbol implies that

R⊗R⊗A = 1⊕.... (70.24)
If we now multiply both sides of eq. (70.24) by A, and use A⊗A = 1⊕...
[which follows from eq. (70.21) and the reality of A], we find R⊗R = A⊕....
Combining this with eq. (70.21), we have

R⊗R = 1⊕A⊕.... (70.25)
That is, the product of a representation with its complex conjugate is al-
ways reducible into a sum that includes (at least) the singlet and adjoint
representations.
For the fundamental representation N of SU(N), we have

N⊗N = 1⊕A, (70.26)
with no other representations on the right-hand side. To seethis, recall that
D(1) = 1,D(N) =D(N) =N, and, as shown in section 24,D(A) =N^2 −1.
From eq. (70.14), we see that there is no room for anything else on the
right-hand side of eq. (70.26).
Consider now a real representation R. From eq. (70.25), withR = R,
we have
R⊗R = 1⊕A⊕.... (70.27)

The singlet on the right-hand side implies the existence of an invariant
symbol with two R indices; this symbol is the Kronecker deltaδij. It is
invariant because

δij→(1−iθaTRa)ik(1−iθaTRa)jlδkl
=δij−iθa[(TRa)ij+ (TRa)ji] +O(θ^2 ). (70.28)
The term in square brackets vanishes by hermiticity and eq. (70.18). The
fact thatδij=δjiimplies that the singlet on the right-hand side of eq. (70.28)
appears in the symmetric part of this product of two identical representa-
tions.
The fundamental representation N of SO(N) is real, and we have

N⊗N = 1S⊕AA⊕SS. (70.29)
The subscripts tell whether the representation appears in the symmetric or
antisymmetric part of the product. The representation S corresponds to
a field with a symmetric traceless pair of fundamental indices: φij=φji,

70: Group Representations 417

φii= 0, where the repeated index is summed. We haveD(1) = 1,D(N) =
N, and, as shown in section 24,D(A) =^12 N(N−1). Also, a traceless
symmetric tensor hasD(S) =^12 N(N+1)−1 independent components; thus
eq. (70.14) is fulfilled.
Consider now a pseudoreal representation R. Since R is equivalent to its
complex conjugate, up to a change of basis, eq. (70.27) stillholds. However,
we cannot identifyδijas the corresponding invariant symbol, because then
eq. (70.28) shows that R would have to be real, rather than pseudoreal.
From the perspective of the direct product, the only alternative is to have
the singlet appear in the antisymmetric part of the product,rather than
the symmetric part. The corresponding invariant symbol must then be
antisymmetric on exchange of its two R indices.
An example (the only one that will be of interest to us) is the funda-
mental representation of SU(2). For SU(N) in general, another invariant
symbol is the Levi-Civita tensorεi 1 ...iN, which carriesNfundamental in-
dices and is completely antisymmetric. It is invariant because, under an
SU(N) transformation,

εi 1 ...iN→Ui 1 j^1 ...UiNjNεj 1 ...jN
= (detU)εi 1 ...iN. (70.30)
Since detU= 1 for SU(N), we see that the Levi-Civita symbol is invariant.
We can similarly considerεi^1 ...iN, which carriesNcompletely antisymmetric
antifundamental indices. For SU(2), the Levi-Civita symbol isεij=−εji;
this is the two-index invariant symbol that corresponds to the singlet in the
product

2 ⊗2 = 1A⊕ (^3) S, (70.31)
where 3 is the adjoint representation.
We can useεijandεijto raise and lower SU(2) indices. This is another
way to see that there is no distinction between the fundamental represen-
tation 2 and its complex conjugate2. That is, if we have a fieldφiin the
representation 2, we can get a field in the representation2 by raising the
index:φi=εijφj.
The structure constantsfabcare another invariant symbol. This follows
from (TAa)bc=−ifabc, since we have seen that generator matrices (in any
representation) are invariant. Alternatively, given the generator matrices
in a representation R, we can write
T(R)fabc=−iTr(TRa[TRb,TRc]). (70.32)
Since the right-hand side is invariant, the left-hand side must be as well.

70: Group Representations 418

If we use an anticommutator in place of the commutator in eq. (70.32),
we get another invariant symbol,

A(R)dabc≡^12 Tr(TRa{TRb,TRc}), (70.33)
whereA(R) is theanomaly coefficient of the representation. The cyclic
property of the trace implies thatA(R)dabcis symmetric on exchange of
any pair of indices. Using eq. (70.18), we can see that

A(R) =−A(R). (70.34)
Thus, if R is real or pseudoreal,A(R) = 0. We also have

A(R 1 ⊕R 2 ) =A(R 1 ) +A(R 2 ), (70.35)
A(R 1 ⊗R 2 ) =A(R 1 )D(R 2 ) +D(R 1 )A(R 2 ). (70.36)
We normalize the anomaly coefficient so that it equals one for the smallest
complex representation. In particular, for SU(N) withN≥3, the smallest
complex representation is the fundamental, andA(N) = 1. For SU(2), all
representations are real or pseudoreal, andA(R) = 0 for all of them.

Reference Notes
More group and representation theory can be found inRamond II.

Problems
70.1) Verify eq. (70.10).

70.2) a) Use eqs. (70.12) and (70.26) to computeT(A) for SU(N).

b) For SU(2), the adjoint representation is specified by (TAa)bc =
−iεabc. Use this to computeT(A) explicitly for SU(2). Does your
result agree with part (a)?
c) Consider the SU(2)subgroupof SU(N) that acts on the first two
components of the fundamental representation of SU(N). Under this
SU(2) subgroup, the N of SU(N) transforms as 2⊕(N−2)1’s. Us-
ing eq. (70.26), figure out how the adjoint representation ofSU(N)
transforms under this SU(2) subgroup.
d) Use your results from parts (b) and (c) to computeT(A) for SU(N).
Does your result agree with part (a)?
70: Group Representations 419

70.3) a) Consider the SO(3) subgroup of SO(N) that acts on the first three
components of the fundamental representation of SO(N). Under this
SO(3) subgroup, the N of SO(N) transforms as 3⊕(N−3)1’s. Us-
ing eq. (70.29), figure out how the adjoint representation ofSO(N)
transforms under this SO(3) subgroup.
b) Use your results from part (a) and from problem 70.2 to compute
T(A) for SO(N).

70.4) a) For SU(N), we have

N⊗N =AA⊕SS, (70.37)
whereAcorresponds to a field with two antisymmetric fundamental
SU(N) indices,φij =−φji, andScorresponds to a field with two
symmetric fundamental SU(N) indices,φij= +φji. ComputeD(A)
andD(S).
b) By considering an SU(2) subgroup of SU(N), computeT(A) and
T(S).
c) For SU(3), show thatA=3.
d) By considering an SU(3) subgroup of SU(N), computeA(A) and
A(S).
70.5) Consider a fieldφiin the representation R 1 and a fieldχI in the
representation R 2. Their productφiχIis then in the direct product
representation R 1 ⊗R 2 , with generator matrices given by eq. (70.13).
a) Prove the distribution rule for the covariant derivative,

[Dμ(φχ)]iI= (Dμφ)iχI+φi(Dμχ)I. (70.38)
b) Consider a fieldφiin the complex representation R. Show that
∂μ(φ†iφi) = (Dμφ†)iφi+φ†i(Dμφ)i. (70.39)
Explain why this is a special case of eq. (70.38).
70.6) The field strength in Yang-Mills theory is in the adjoint representa-
tion, and so its covariant derivative is

(DρFμν)a=∂ρFμνa −igAcρ(TAc)abFμνb. (70.40)
Prove theBianchi identity,
(DμFνρ)a+ (DνFρμ)a+ (DρFμν)a= 0. (70.41)
71: The Path Integral for Nonabelian Gauge Theory 420

71 The Path Integral for Nonabelian Gauge Theory (53, 69)
Theory
Prerequisite: 53, 69
We wish to evaluate the path integral for nonabelian gauge theory (also
known as Yang–Mills theory),

Z(J)∝
∫
DA eiSYM(A,J), (71.1)
SYM(A,J) =
∫
d^4 x
[
−^14 FaμνFμνa +JaμAaμ
]
. (71.2)

In section 57, we evaluated the path integral for U(1) gauge theory by
arguing that, in momentum space, the component of the U(1) gauge field
parallel to the four-momentumkμdid not appear in the action, and hence
should not be integrated over. This argument relied on the form of the
U(1) gauge transformation,

Aμ(x)→Aμ(x)−∂μΓ(x). (71.3)
In the nonabelian case, however, the gauge transformation is nonlinear,

Aμ(x)→U(x)Aμ(x)U†(x) +giU(x)∂μU†(x), (71.4)
whereAμ(x) =Aaμ(x)Ta. For an infinitesimal transformation,

U(x) =I−igθ(x) +O(θ^2 )
=I−igθa(x)Ta+O(θ^2 ), (71.5)
we have
Aμ(x)→Aμ(x) +ig[Aμ(x),θ(x)]−∂μθ(x), (71.6)

or equivalently

Aaμ(x)→Aaμ(x)−gfabcAbμ(x)θc(x)−∂μθa(x)
=Aaμ(x)−[δac∂μ+gfabcAbμ(x)]θc(x)
=Aaμ(x)−[δac∂μ−igAbμ(−ifbac)]θc(x)
=Aaμ(x)−[δac∂μ−igAbμ(TAb)ac]θc(x)
=Aaμ(x)−Dacμθc(x), (71.7)
whereDacμ is the covariant derviative in the adjoint representation. We
see the similarity with the abelian case, eq. (71.3). However, the fact that

71: The Path Integral for Nonabelian Gauge Theory 421

it isDμthat appears in eq. (71.7), rather than∂μ, means that we cannot
account for gauge redundancy in the path integral by simply excluding the
components ofAaμthat are parallel tokμ. We will have to do something
more clever.
Consider an ordinary integral of the form

Z∝
∫
dxdy eiS(x), (71.8)
where bothxandyare integrated from minus to plus infinity. Becausey
does not appear inS(x), the integral overyis redundant. We can then
defineZby simply dropping the integral overy,

Z≡
∫
dxeiS(x). (71.9)
This is how we dealt with gauge redundancy in the abelian case.
We could get the same answer by inserting a delta function, rather than
by dropping theyintegral:

Z=
∫
dxdy δ(y)eiS(x). (71.10)
Furthermore, the argument of the delta function can be shifted by an ar-
bitrary function ofx, without changing the result:

Z=
∫
dxdy δ(y−f(x))eiS(x). (71.11)
Suppose we are not givenf(x) explicitly, but rather are told thaty=f(x)
is the unique solution, for fixedx, ofG(x,y) = 0. Then we can write

δ(G(x,y)) =
δ(y−f(x))
|∂G/∂y|
, (71.12)
where we have used a standard rule for delta functions. We candrop the
absoute-value signs if we assume that∂G/∂yis positive when evaluated at
y=f(x). Then we have

Z=
∫
dxdy
∂G
∂y
δ(G)eiS. (71.13)
Now let us generalize this result to an integral overdnxdny. We will need
nfunctionsGi(x,y) to fix all ncomponents ofy. The generalization of
eq. (71.13) is

Z=
∫
dnxdnydet
(
∂Gi
∂yj
)
∏
iδ(Gi)e
iS. (71.14)
71: The Path Integral for Nonabelian Gauge Theory 422

Now we are ready to translate these results to path integralsover non-
abelian gauge fields. The role of the redundant integration variableyis
played by the set of all gauge transformationsθa(x). The role of the inte-
gration variablesxandytogether is played by the gauge fieldAaμ(x). The
role ofGis played by agauge-fixing function. We will use the gauge-fixing
function appropriate forRξgauge, which is

Ga(x)≡∂μAaμ(x)−ωa(x), (71.15)
whereωa(x) is a fixed, arbitrarily chosen function ofx. (We will see how
the parameterξenters later.) In eq. (71.15), the spacetime argumentxand
the indexaplay the role of the indexiin eq. (71.14). Our path integral
becomes

Z(J)∝
∫
DAdet
(
δG
δθ
)
∏
x,aδ(G)e
iSYM, (71.16)
whereSYMis given by eq. (71.2).
Now we have to evaluate the functional derivativeδGa(x)/δθb(y), and
then its functional determinant. From eqs. (71.7) and (71.15), we find that,
under an infinitesimal gauge transformation,

Ga(x)→Ga(x)−∂μDabμθb(x). (71.17)
Thus we have
δGa(x)
δθb(y)

=−∂μDabμδ^4 (x−y), (71.18)
where the derivatives are with respect tox.
Now we need to compute the functional determinant of eq. (71.18).
Luckily, we learned how to do this in section 53. A functionaldetermi-
nant can be written as a path integral over complex Grassmannvariables.
So let us introduce the complex Grassmann fieldca(x), and its hermitian
conjugate ̄ca(x). (We use a bar rather than a dagger to keep the notation
a little less cluttered.) These fields are calledFaddeev-Popov ghosts. Then
we can write

det
δGa(x)
δθb(y)
∝
∫
DcD ̄c eiSgh, (71.19)
where the ghost action isSgh=

∫
d^4 xLgh, and the ghost lagrangian is
Lgh= ̄ca∂μDabμcb
=−∂μ ̄caDμabcb
=−∂μ ̄ca∂μca+ig∂μ ̄caAcμ(TAc)abcb
=−∂μ ̄ca∂μca+gfabcAcμ∂μ ̄cacb. (71.20)
71: The Path Integral for Nonabelian Gauge Theory 423

We dropped a total divergence in the second line. We see thatca(x) has
the standard kinetic term for a complex scalar field. (We needthe factor of
iin front ofSghin eq. (71.19) for this to work out; this factor affects only
the overall phase ofZ(J), and so we can choose it at will.) The ghost field
is also a Grassmann field, and so a closed loop of ghost lines ina Feynman
diagram carries an extra factor of minus one. We see from eq. (71.20) that
the ghost field interacts with the gauge field, and so we will have such loops.
Since the particles associated with the ghost field do not in fact exist
(and would violate the spin-statistics theorem if they did), it must be that
the amplitude to produce them in any scattering process is zero. This is
indeed the case, as we will discuss in section 74.
We note that in abelian gauge theory, wherefabc = 0, there is no
interaction term for the ghost field. In that case, it is simply an extra free
field, and we can absorb its path integral into the overall normalization.
We have one final trick to perform. Our gauge-fixing function,Ga(x)
contains an arbitrary functionωa(x). The path integralZ(J) is, however,
independent ofωa(x). So, we can multiplyZ(J) by an arbitrary functional
ofω, and then perform a path integral overω; the result can change only
the overall normalization ofZ(J). In particular, let us multiplyZ(J) by

exp
[
−
i
2 ξ
∫
d^4 xωaωa
]
. (71.21)

Because of the delta-functional in eq. (71.16), it is easy tointegrate overω.
The final result forZ(J) is

Z(J)∝
∫
DADc ̄Dcexp
(
iSYM+iSgh+iSgf
)
, (71.22)
whereSYMis given by eq. (71.2),Sghis given by the integral overd^4 xof
eq. (71.20), andSgf(gf stands forgauge fixing) is given by the integral over
d^4 xof
Lgf=−^12 ξ−^1 ∂μAaμ∂νAaν. (71.23)
In the next section, we will derive the Feynman rules that follow from
this path integral.

72: The Feynman Rules for Nonabelian Gauge Theory 424

72 The Feynman Rules for Nonabelian Gauge Theory (71)
Theory
Prerequisite: 71
Let us begin by considering nonabelian gauge theory withoutany scalar or
spinor fields. The lagrangian is

LYM=−^14 FeμνFμνe
=−^14 (∂μAeν−∂νAeμ+gfabeAaμAbν)(∂μAeν−∂νAeμ+gfcdeAcμAdν)
=−^12 ∂μAeν∂μAeν+^12 ∂μAeν∂νAeμ
−gfabeAaμAbν∂μAeν−^14 g^2 fabefcdeAaμAbνAcμAdν. (72.1)
To this we should add the gauge-fixing term forRξgauge,

Lgf=−^12 ξ−^1 ∂μAeμ∂νAeν. (72.2)
Adding eqs. (72.1) and (72.2), and doing some integrations-by-parts in the
quadratic terms, we find

LYM+Lgf=^12 Aeμ(gμν∂^2 −∂μ∂ν)Aeν+^12 ξ−^1 Aeμ∂μ∂νAeν
−gfabcAaμAbν∂μAcν−^14 g^2 fabefcdeAaμAbνAcμAdν. (72.3)
The first line of eq. (72.3) yields the gluon propagator inRξgauge,

∆ ̃abμν(k) = δ
ab
k^2 −iǫ
(
gμν−
kμkν
k^2
+ξ
kμkν
k^2
)
. (72.4)

The second line of eq. (72.3) yields three- and four-gluon vertices, shown in
fig. (72.1). The three-gluon vertex factor is

iVabcμνρ(p,q,r) =i(−gfabc)(−irμgνρ)
+ [ 5 permutations of (a,μ,p),(b,ν,q),(c,ρ,r) ]
=gfabc[(q−r)μgνρ+ (r−p)νgρμ+ (p−q)ρgμν]. (72.5)
The four-gluon vertex factor is

iVabcdμνρσ=−ig^2 fabefcdegμρgνσ
+ [ 5 permutations of (b,ν),(c,ρ),(d,σ) ]
=−ig^2 [fabefcde(gμρgνσ−gμσgνρ)
+facefdbe(gμσgρν−gμνgρσ)
+fadefbce(gμνgσρ−gμρgσν) ]. (72.6)
72: The Feynman Rules for Nonabelian Gauge Theory 425

b
a
b
μ
ν
p
q
r
a
μ
c
ρ σ
d
c
ν ρ
Figure 72.1: The three-gluon and four-gluon vertices in nonabelian gauge
theory.

These vertex factors are quite a bit more complicated that the ones we
are used to, and they lead to rather involved formulae for scattering cross
sections. For example, the tree-levelgg→ggcross section (wheregis a
gluon), averaged over initial spins and colors and summed over final spins
and colors, has 12,996 terms! Of course, many are identical and the final
result can be expressed much more simply, but this is no help to us at the
initial stages of computation. For this reason, we postponeany attempt
at tree-level calculations until section 81, where we will make use of some
techniques (color ordering and Gervais-Neveu gauge) that,combined with
spinor-helicity methods, greatly reduce the necessary labor.
For loop calculations, we need to include the ghosts. The ghost la-
grangian is

Lgh=−∂μ ̄cbDbcμcc
=−∂μ ̄cc∂μcc+ig∂μ ̄cbAaμ(TAa)bccc
=−∂μ ̄cc∂μcc+gfabcAaμ∂μ ̄cbcc. (72.7)
The ghost propagator is

∆ ̃ab(k^2 ) = δ
ab
k^2 −iǫ
. (72.8)
Because the ghosts are complex scalars, their propagators carry a charge
arrow. The ghost-ghost-gluon vertex shown in fig. (72.2); the associated
vertex factor is

iVμabc(q,r) =i(gfabc)(−iqμ)
=gfabcqμ. (72.9)
72: The Feynman Rules for Nonabelian Gauge Theory 426

r
a μ
c b
q
Figure 72.2: The ghost-ghost-gluon vertex in nonabelian gauge theory.
i
a μ
j
Figure 72.3: The quark-quark-gluon vertex in nonabelian gauge theory.
If we include a quark coupled to the gluons, we have the quark la-
grangian

Lq=iΨiD/ijΨj−mΨiΨi
=iΨi/∂Ψi−mΨiΨi+gAaμΨiγμTijaΨj. (72.10)
The quark propagator is

S ̃ij(p) =(−p/+m)δij
p^2 +m^2 −iǫ
. (72.11)
The quark-quark-gluon vertex shown in fig. (72.3); the associated vertex
factor is
iVμaij =igγμTija. (72.12)

If the quark is in a representation R other than the fundamental, thenTija
becomes (TRa)ij.

Problems
72.1) Consider a complex scalar fieldφiin a representation R of the gauge
group. Find the vertices that involve this field, and the associated
vertex factors.

73: The Beta Function in Nonabelian Gauge Theory 427

73 The Beta Function in Nonabelian Gauge Theory (70, 72)
Theory
Prerequisite: 70, 72
In this section, we will do enough loop calculations to compute the beta
function for the Yang–Mills couplingg.
We can write the complete lagrangian, includingZfactors, as

L=^12 Z 3 Aaμ(gμν∂^2 −∂μ∂ν)Aaν+^12 ξ−^1 Aaμ∂μ∂νAaν
−Z 3 ggfabcAaμAbν∂μAcν−^14 Z 4 gg^2 fabefcdeAaμAbνAcμAdν
−Z 2 ′∂μC ̄a∂μCa+Z 1 ′gfabcAcμ∂μC ̄aCb
+iZ 2 Ψi/∂Ψi−ZmmΨiΨi+Z 1 gAaμΨiγμTijaΨj. (73.1)
Note that the gauge-fixing term in the first line does not need aZfactor;
we saw in section 62 that theξ-dependent term in the propagator is not
renormalized.
We see thatgappears in several places inL, and gauge invariance leads
us to expect that it will renormalize in the same way in each place. If
we rewriteLin terms of bare fields and parameters, and compare with
eq. (73.1), we find that

g^20 =
Z 12
Z 22 Z 3
g^2 μ ̃ε=
Z 12 ′
Z^22 ′Z 3
g^2 μ ̃ε=
Z 32 g
Z 33
g^2 μ ̃ε=
Z 4 g
Z 32
g^2 μ ̃ε, (73.2)
whered= 4−εis the number of spacetime dimensions. To prove eq. (73.2),
we have to derive the nonabelian analogs of the Ward identities, known as
Slavnov-Taylor identities. For now, we simply assume that eq. (73.2) holds;
we will return to this issue in section 74.
The simplest computation to perform is the renormalization of the
quark-quark-gluon vertex. This is partly because much of the calculation
is the same as it is in spinor electrodynamics, and so we can make use of
our results in section 62. We then must computeZ 1 ,Z 2 , andZ 3. We will
work in Feynman gauge, and use theMS renormalization scheme.
We begin withZ 2. TheO(g^2 ) corrections to the fermion propagator
are shown in fig. (73.1). These diagrams are the same as in spinor elec-
trodynamics, except for the factors related to the color indices. The loop
diagram has a color-factor of (TaTa)ij=C(R)δij. (Here we have allowed
the quark to be in an arbitrary representation R; for notational simplicity,
we will continue to omit the label R on the generator matrices.) In section
62, we found that, in spinor electrodynamics, the divergentpart of this
diagram contributes−(e^2 / 8 π^2 ε)/pto the electron self-energy Σ(/p). Thus

73: The Beta Function in Nonabelian Gauge Theory 428

n
l
p p+l p p p
b a
j k i j i
Figure 73.1: The one-loop and counterterm corrections to the quark prop-
agator in quantum chromodynamics.

b
l
j l l i
b
aμ
ν ν
aμ
j l ll i
ρ ν
c
Figure 73.2: The one-loop corrections to the quark–quark–gluon vertex in
in quantum chromodynamics.

in Yang–Mills gauge theory, the divergent part of this diagram contributes
−(g^2 / 8 π^2 ε)C(R)δijp/to the quark self-energy Σij(/p). This divergent term
must be cancelled by the counterterm contribution of−(Z 2 −1)δijp/. There-
fore, in Yang–Mills theory, with a quark in the representation R, using
Feynman gauge and theMS renormalization scheme, we have

Z 2 = 1−C(R)
g^2
8 π^2
1
ε
+O(g^4 ). (73.3)
Moving on to the quark-quark-gluon vertex, we the contributing one-
loop diagrams are shown in fig. (73.2). The first diagram is again the same
as it is in spinor electrodynamics, except for the color factor of (TbTaTb)ij.
We can simplify this via

TbTaTb=Tb
(
TbTa+ifabcTc
)
=C(R)Ta+^12 ifabc[Tb,Tc]
=C(R)Ta+^12 (ifabc)(ifbcd)Td
=C(R)Ta−^12 (TAa)bc(TAd)cbTd
=
[
C(R)−^12 T(A)
]
Ta. (73.4)
In the second line, we used the complete antisymmetry offabcto replace
TbTcwith^12 [Tb,Tc]. To get the last line, we used Tr(TAaTAd) =T(A)δad. In

73: The Beta Function in Nonabelian Gauge Theory 429

section 62, we found that, in spinor electrodynamics, the divergent part of
this diagram contributes (e^2 / 8 π^2 ε)ieγμto the vertex functioniVμ(p′,p).
Thus in Yang–Mills theory, the divergent part of this diagram contributes

[
C(R)−^12 T(A)
] g^2
8 π^2 ε
igTijaγμ (73.5)
to the quark-quark-gluon vertex functioniVaμij(p′,p). This divergent term,
along with any divergent term from the second diagram of fig. (73.2), must
be cancelled by the tree-level vertexiZ 1 gγμTija.
Now we must evaluate the second diagram of fig. (73.2). The divergent
part is independent of the external momenta, and so we can setthem to
zero. Then we get a contribution toiVaμij(0,0) of

(ig)^2 gfabc(TcTb)ij
(
1
i
) 3 ∫ d (^4) ℓ
(2π)^4
γρ(−/ℓ+m)γν
ℓ^2 ℓ^2 (ℓ^2 +m^2 )
×[(ℓ−(−ℓ))μgνρ+ (−ℓ−0)νgρμ+ (0−ℓ)ρgμν]. (73.6)
We can simplify the color factor with the manipulations of eq. (73.4),
fabcTcTb=^12 fabc[Tc,Tb]
=^12 ifabcfcbdTd
=−^12 iT(A)Ta. (73.7)
The numerator in eq. (73.6) is
Nμ=γρ(−γσℓσ+m)γν(2ℓμgνρ−ℓνgρμ−ℓρgμν). (73.8)
We can drop the terms linear inℓ, and make the replacementℓσℓμ →
d−^1 ℓ^2 gσμ. Thus we have
Nμ→ −d−^1 ℓ^2 (γργσγν)(2gσμgνρ−gσνgρμ−gσρgμν)
→ −d−^1 ℓ^2 (2γνγμγν−γμγνγν−γργργμ)
→ −d−^1 ℓ^2 (2(d−2) +d+d)γμ. (73.9)
Because we are only keeping track of the divergent term, we are free to set
d= 4, which yields
Nμ→− 3 ℓ^2 γμ. (73.10)
Using eqs. (73.7) and (73.10) in eq. (73.6), we get
3
2 T(A)g
(^3) Ta
ijγ
μ
∫
d^4 ℓ
(2π)^4

1
ℓ^2 (ℓ^2 +m^2 )
. (73.11)
73: The Beta Function in Nonabelian Gauge Theory 430

l
k
μ
a
k
b
ν
c ρ
k
b
ν
k
μ
a
l
l
k+l
d σ
k
μ
a
k
b
ν
k
μ
a
k
b
ν
k
μ
a
k
b
ν
k+l
c
l
d
k+l
Figure 73.3: The one-loop and counterterm corrections to the gluon prop-
agator in quantum chromodynamics.

After continuing toddimensions, the integral becomesi/ 8 π^2 ε+O(ε^0 ).
Combining eqs. (73.5) and (73.6), we find that the divergent part of the
quark-quark-gluon vertex function is

Vaμij(0,0)div=
(
Z 1 +
[
C(R)−^12 T(A)
] g 2
8 π^2 ε
+^32 T(A)
g^2
8 π^2 ε
)
gTijaγμ.
(73.12)
RequiringVaμij(0,0) to be finite yields

Z 1 = 1−
[
C(R) +T(A)
] g 2
8 π^2
1
ε
+O(g^4 ) (73.13)
in Feynman gauge and theMS renormalization scheme.
Note that we have found thatZ 1 does not equalZ 2. In electrodynamics,
we argued that gauge invariance requires all derivatives inthe lagrangian
to be covariant derivatives, and that both pieces ofDμ=∂μ−ieAμshould
therefore be renormalized by the same factor; this then implies thatZ 1
must equalZ 2. In Yang–Mills theory, however, this argument fails. This
failure is due to the introduction of the ordinary derivative in the gauge-
fixing function forRξgauge: once we have addedLgfandLghtoLYM, we
find that both ordinary and covariant derivatives appear. (This is especially
obvious forLgh.) Therefore, to be certain of what gauge invariance does and
does not imply, we must derive the appropriate Slavnov-Taylor identities,
a subject we will take up in section 74.
Next we turn to the calculation ofZ 3. TheO(g^2 ) corrections to the
gluon propagator are shown in fig. (73.3). The first diagram isproportional
to

∫
d^4 ℓ/ℓ^2 ; as we saw in section 65, this integral vanishes after dimensional
regularization.

73: The Beta Function in Nonabelian Gauge Theory 431

The second diagram yields a contribution toiΠμνab(k) of
1
2 g
(^2) facdfbcd
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Nμν
ℓ^2 (ℓ+k)^2

, (73.14)
where the one-half is a symmetry factor, and

Nμν= [(k+ℓ)−(−ℓ))μgρσ+ (−ℓ−(−k))ρgσμ+ ((−k)−(k+ℓ))σgμρ]
×[(−k−ℓ)−ℓ)νgρσ+ (ℓ−k)ρδσν+ (k−(−k−ℓ))σδνρ]
=−[(2ℓ+k)μgρσ−(ℓ−k)ρgσμ−(ℓ+2k)σgμρ]
×[(2ℓ+k)νgρσ−(ℓ−k)ρδσν−(ℓ+2k)σδνρ] (73.15)
The color factor can be simplified viafacdfbcd=T(A)δab. We combine de-
nominators with Feynman’s formula, and continue tod= 4−εdimensions;
we now have

−^12 g^2 T(A)δabμ ̃ε
∫ 1
0
dx
∫ ddq
(2π)d
Nμν
(q^2 +D)^2
, (73.16)
whereD=x(1−x)k^2 andq=ℓ+xk. The numerator is

Nμν =−[(2q+(1− 2 x)k)μgρσ−(q−(1+x)k)ρgσμ−(q+(2−x)k)σgμρ]
×[(2q+(1− 2 x)k)νgρσ−(q−(1+x)k)ρδσν−(q+(2−x)k)σδνρ].
(73.17)
Terms linear inqwill integrate to zero, and so we have

Nμν→ − 2 q^2 gμν−(4d−6)qμqν
−[(1+x)^2 + (2−x)^2 ]k^2 gμν
−[d(1− 2 x)^2 + 2(1− 2 x)(1+x)
−2(2−x)(1+x)−2(2−x)(1− 2 x)]kμkν. (73.18)
Since we are only interested in the divergent part, we can go ahead and set
d= 4 in the numerator. We can also make the replacementqμqν→^14 q^2 gμν.
Then we find

Nμν→ −^92 q^2 gμν−(5− 2 x+2x^2 )k^2 gμν+ (2+10x− 10 x^2 )kμkν. (73.19)
We saw in section 62 that, when integrated against (q^2 +D)−^2 ,q^2 can be
replaced with (^2 d−1)−^1 D; in our case this is− 2 x(1−x)k^2. This yields

Nμν→ −(5− 11 x+11x^2 )k^2 gμν+ (2+10x− 10 x^2 )kμkν. (73.20)
73: The Beta Function in Nonabelian Gauge Theory 432

We now use

μ ̃ε
∫
ddq
(2π)d
1
(q^2 +D)^2
=
i
8 π^2 ε
+O(ε^0 ) (73.21)
in eq. (73.16) to get

−
ig^2
16 π^2
T(A)δab
1
ε
∫ 1
0
dxNμν+O(ε^0 ). (73.22)
Performing the integral overxyields

−
ig^2
16 π^2
T(A)δab
1
ε
(
−^196 k^2 gμν+^113 kμkν
)
(73.23)
as the divergent contribution of the second diagram toiΠμνab(k).
Next we have the third diagram of fig. (73.3), which makes a contribu-
tion toiΠμνab(k) of

(−1)g^2 facdfbdc
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
(ℓ+k)μℓν
ℓ^2 (ℓ+k)^2

, (73.24)
where the factor of minus one is from the closed ghost loop. The color factor
isfacdfbdc=−T(A)δab. After combining denominators, the numerator
becomes

(ℓ+k)μℓν = (q+ (1−x)k)μ(q−xk)ν
→^14 q^2 gμν−x(1−x)kμkν
→ −^12 x(1−x)k^2 gμν−x(1−x)kμkν. (73.25)
We then use eq. (73.21) in eq. (73.24); performing the integral overxyields

−
ig^2
8 π^2
T(A)δab
1
ε
(
− 121 k^2 gμν−^16 kμkν
)
(73.26)
as the divergent contribution of the third diagram toiΠμνab(k).
Finally, we have the fourth diagram. This is the same as it is in spinor
electrodynamics, except for the color factor of Tr(TaTb) = T(R)δab. If
there is more than one flavor of quark, each contributes separately, leading
to a factor of the number of flavorsnF. Then, using our results in section
62, we find

−
ig^2
6 π^2
nFT(R)δab
1
ε
(
k^2 gμν−kμkν
)
(73.27)
as the divergent contribution of the fourth diagram toiΠμνab(k).

73: The Beta Function in Nonabelian Gauge Theory 433

Adding up eqs. (73.23), (73.26), and (73.27), as well as the counterterm
contriubtion, we find that the gluon self-energy is transverse,

Πμνab(k) = Π(k^2 )(k^2 gμν−kμkν)δab, (73.28)
and that

Π(k^2 )div=−(Z 3 −1) +
[
5
3 T(A)−
4
3 nFT(R)
] g 2
8 π^2
1
ε
+O(g^4 ). (73.29)
Thus we find

Z 3 = 1 +
[
5
3 T(A)−
4
3 nFT(R)
] g 2
8 π^2
1
ε
+O(g^4 ) (73.30)
in Feynman gauge and theMS renormalization scheme.
Let us collect our results:

Z 1 = 1−
[
C(R) +T(A)
] g 2
8 π^2
1
ε
+O(g^4 ), (73.31)
Z 2 = 1−C(R)
g^2
8 π^2
1
ε
+O(g^4 ), (73.32)
Z 3 = 1 +
[
5
3 T(A)−
4
3 nFT(R)
] g 2
8 π^2
1
ε
+O(g^4 ), (73.33)
in Feynman gauge and theMS renormalization scheme. We define

α≡
g^2
4 π
. (73.34)
Then we have

α 0 =
Z 12
Z^22 Z 3
αμ ̃ε. (73.35)
Let us write

ln
(
Z 3 −^1 Z 2 −^2 Z 12
)
=
∑∞
n=1
Gn(α)
εn
. (73.36)
Then we have

lnα 0 =
∑∞
n=1
Gn(α)
εn
+ lnα+εln ̃μ. (73.37)
From eqs. (73.31–73.33), we get

G 1 (α) =−
[
11
3 T(A)−
4
3 nFT(R)
]α
2 π
+O(α^2 ). (73.38)
Then, the general analysis of section 28 yields

β(α) =α^2 G′ 1 (α), (73.39)
73: The Beta Function in Nonabelian Gauge Theory 434

where the prime denotes differentiation with respect toα. Thus we find

β(α) =−
[
11
3 T(A)−
4
3 nFT(R)
]α 2
2 π
+O(α^3 ). (73.40)
in nonabelian gauge theory withnFDirac fermions in the representation R
of the gauge group.
We can, if we like, restate eq. (73.40) in terms ofgas

β(g) =−
[
11
3 T(A)−
4
3 nFT(R)
] g 3
16 π^2
+O(g^5 ). (73.41)
To go from eq. (73.40) to eq. (73.41), we useα=g^2 / 4 πand ̇α=gg/ ̇ 2 π,
where the dot denotesd/dlnμ.
In quantum chromodynamics, the gauge group is SU(3), and thequarks
are in the fundamental representation. ThusT(A) = 3 andT(R) =^12 , and
the factor in square brackets in eq. (73.41) is 11−^23 nF. So fornF≤16, the
beta function is negative: the gauge coupling in quantum chromodynamics
gets weaker at high energies, and stronger at low energies.
This has dramatic physical consequences. Perturbation theory cannot
serve as a reliable guide to the low-energy physics. And indeed, in nature we
do not see isolated quarks or gluons. (Quarks, in particular, have fractional
electric charges and would be easy to discover.) The appropriate conclusion
is that color isconfined: all finite-energy states are invariant under a global
SU(3) transformation. This has not yet been rigorously proven, but it is
the only hypothesis that is consistent with all of the available theoretical
and experimental information.

Problems
73.1) Compute the beta function forgin Yang–Mills theory with a complex
scalar field in the representation R of the gauge group. Hint:all the
real work has been done already in this section, problem 72.1, and
section 66.

73.2) Write down the beta function for the gauge coupling in Yang–Mills
theory with several Dirac fermions in the representations Ri, and
several complex scalars in the representations R′j.

73.3) Compute the one-loop contributions to the anomalous dimensions of
m, Ψ, andAμ.

74: BRST Symmetry 435

74 BRST Symmetry (70, 71)
Prerequisite: 70, 71
In this section we will rederive the gauge-fixed path integral for nonabelian
gauge theory from a different point of view. We will discover that the
complete gauge-fixed lagrangian,L≡LYM+Lgf+Lgh, still has a residual
form of the gauge symmetry, known asBecchi-Rouet-Stora-Tyutin symme-
try, orBRST symmetryfor short. BRST symmetry can be used to derive
the Slavnov-Taylor identities that, among other useful things, show that
the coupling constant is renormalized by the same factor at each of its ap-
pearances inL. Also, we can use BRST symmetry to show that gluons
whose polarizations are not both spacelike and transverse (perpendicular
to the four-momentum) decouple from physical scattering amplitudes (as
do particles that are created by the ghost field).
Consider a nonabelian gauge theory with a gauge fieldAaμ(x), and a
scalar or spinor fieldφi(x) in the representation R. Then, under an in-
finitesimal gauge transformation parameterized byθa(x), we have

δAaμ(x) =−Dabθb(x), (74.1)
δφi(x) =−igθa(x)(TRa)ijφj(x). (74.2)
We now introduce a scalar Grassmann fieldca(x) in the adjoint represen-
tation; this field will turn out to be the ghost field that we introduced in
section 71. We define an infinitesimal BRST transformation via

δBAaμ(x)≡Dabμcb(x) (74.3)
=∂μca(x)−gfabcAcμ(x)cb(x), (74.4)
δBφi(x)≡igca(x)(TRa)ijφj(x). (74.5)
This is simply an infinitesimal gauge transformation, with the ghost field
ca(x) in place of the infinitesimal parameter−θa(x). Therefore, any combi-
nation of fields that is gauge invariant is also BRST invariant. In particular,
the Yang–Mills lagrangianLYM(including the appropriate lagrangian for
the scalar or spinor fieldφi) is BRST invariant,

δBLYM= 0. (74.6)
We now place a further restriction on the BRST transformation: we
require a BRST variation of a BRST variation to be zero. This requirement
will determine the BRST transformation of the ghost field. Consider

δB(δBφi) =ig(δBca)(TRa)ijφj−igca(TRa)ijδBφj. (74.7)
74: BRST Symmetry 436

There is a minus sign in front of the second term becauseδBacts as an
anticommuting object, and it generates a minus sign when it passes through
another anticommuting object, in this caseca. Using eq. (74.5), we have

δB(δBφi) =ig(δBca)(TRa)ijφj−g^2 cacb(TRaTRb)ikφk. (74.8)
We now usecbca=−cacbin the second term to replaceTRaTRbwith its anti-
symmetric part,^12 [TRa,TRb] =i 2 fabcTRc. Then, after relabeling some dummy
indices, we have

δB(δBφi) =ig(δBcc+^12 gfabccacb)(TRc)ijφj. (74.9)
The right-hand side of eq. (74.9) will vanish for allφj(x) if and only if

δBcc(x) =−^12 gfabcca(x)cb(x). (74.10)
We therefore adopt eq. (74.10) as the BRST variation of the ghost field.
Let us now check to see that the BRST variation of the BRST variation
of the gauge field also vanishes. From eq. (74.4) we have

δB(δBAaμ) = (δab∂μ−gfabcAcμ)(δBcb)−gfabc(δBAcμ)cb
=Dμab(δBcb)−gfabc(Dμcdcd)cb
=Dμab(δBcb)−gfabc(∂μcc)cb+g^2 fabcfcdeAeμcdcb. (74.11)
We now use the antisymmetry offabcin the second term to replace (∂μcc)cb
with its antisymmetric part,

(∂μc[c)cb]≡^12 (∂μcc)cb−^12 (∂μcb)cc
=^12 (∂μcc)cb+^12 cc(∂μcb)
=^12 ∂μ(cccb). (74.12)
Similarly, we use the antisymmetry ofcdcbin the third term to replace
fabcfcdewith its antisymmetric part,

1
2 (f
abcfcde−fadcfcbe) =− 1
2 [(T
b
A)
ac(Td
A)
ce−(Td
A)
ac(Tb
A)
ce]
=−^12 ifbdh(TAh)ae
=−^12 fbdhfhae, (74.13)
which is just the Jacobi identity. Now we have

δB(δBAaμ) =Dabμ(δBcb)−^12 gfabc(∂μcccb)−^12 g^2 fbdhfhaeAeμcdcb
=Dahμ(δBch)−(δah∂μ−gfaheAeμ)^12 gfbchcccb
=Dahμ(δBch+^12 gfbchcbcc). (74.14)
74: BRST Symmetry 437

We see that this vanishes if the BRST variation of the ghost field is given
by eq. (74.10).
Now we introduce theantighostfield ̄ca(x). We take its BRST trans-
formation to be
δB ̄ca(x) =Ba(x), (74.15)

whereBa(x) is a commuting (as opposed to Grassmann) scalar field, the
Lautrup-Nakanishi auxiliary field. BecauseBa(x) is itself a BRST variation,
we have
δBBa(x) = 0. (74.16)
Note that eq. (74.15) is in apparent contradiction with eq. (74.10). How-
ever, there is actually no need to identify ̄ca(x) as the hermitian conjugate
ofca(x). The role of these fields (in producing the functional determinant
that must accompany the gauge-fixing delta functional) is fulfilled as long
asca(x) and ̄ca(x) are treated as independent when we integrate them;
whether or not they are hermitian conjugates of each other isirrelevant.
We identified them as hermitian conjugates in section 71 onlyfor the sake
of familiarity in deriving the associated Feynman rules. Now, however, we
must abandon this notion. In fact, it will be most convenientto treatca(x)
and ̄ca(x) as two real Grassmann fields.
Now that we have introduced a collection of new fields—ca(x), ̄ca(x),
andBa(x)—what are we to do with them?
Consider adding toLYMa new term that is the BRST variation of some
objectO,
L=LYM+δBO. (74.17)

ClearlyLis BRST invariant, becauseLYMis, and becauseδB(δBO) = 0.
We will see that addingδBOcorresponds to fixing a gauge; which gauge we
get depends onO.
We will choose

O(x) = ̄ca(x)
[
1
2 ξB
a(x)−Ga(x)
]
, (74.18)
whereGa(x) is a gauge-fixing function, andξis a parameter. If we further
choose
Ga(x) =∂μAaμ(x), (74.19)

then we end up withRξgauge.
Let us see how this works. We have

δBO= (δB ̄ca)
[
1
2 ξB
a−∂μAa
μ
]
− ̄ca
[
1
2 ξ(δBB
a)−∂μ(δBAa
μ)
]
. (74.20)

There is a minus sign in front of the second set of terms becauseδBacts
as an anticommuting object, and so it generates a minus sign when it

74: BRST Symmetry 438

passes through another anticommuting object, in this case ̄ca. Now using
eqs. (74.3), (74.15), and (74.16), we get

δBO=^12 ξBaBa−Ba∂μAaμ+ ̄ca∂μDabμcb. (74.21)
We see that the last term is the ghost lagrangianLghthat we found in
section 71. If we like, we can integrate the ordinary derivative by parts, so
that it acts on the antighost field,

δBO →^12 ξBaBa−Ba∂μAaμ−∂μ ̄caDabμcb. (74.22)
Examining the first two terms in eq. (74.22), we see that no derivatives
act on the auxiliary fieldBa(x). Furthermore, it appears only quadratically
and linearly inδBO. We can, therefore, perform the path integral over it;
the result is equivalent to solving the classical equation of motion

∂(δBO)
∂Ba(x)
=ξBa(x)−∂μAaμ(x) = 0, (74.23)
and substituting the result back intoδBO. This yields

δBO →−^12 ξ−^1 ∂μAaμ∂νAaν−∂μ ̄caDabμcb. (74.24)
We see that the first term is the gauge-fixing lagrangianLgfthat we found
in section 71.
We now take note of all the symmetries of the actionS=

∫
d^4 xL, where
L=LYM+δBO. With our choice ofO, they are: (1) Lorentz invariance; (2)
the discrete symmetries of parity, time reversal, and charge conjugation; (3)
global gauge invariance (that is, invariance under a gauge transformation
with a spacetime-independent parameterθa); (4) BRST invariance; (5)
ghost number conservation; and (6) antighost translation invariance.
Global gauge invariance simply requires every term inLto have all
the group indices contracted in a group-invariant manner. Ghost number
conservation corresponds to assigning ghost number +1 toca,−1 to ̄ca, and
zero to all other fields, and requiring every term inLto have ghost number
zero. Antighost translation invariance corresponds to ̄ca(x)→ ̄ca(x) +χ,
whereχis a Grassmann constant. This leavesLinvariant because, in the
form of eq. (74.22),Lcontains only a derivative of ̄cb(x).
We now claim thatLalready includes all terms consistent with these
symmetries that have coefficients with positive or zero mass dimension.
This means that we will not encounter any divergences in perturbation
theory that cannot be absorbed by including aZ factor for each term
inL. Furthermore, loop corrections should respect the symmetries, and
BRST symmetry requires thatgrenormalize in the same way at each of

74: BRST Symmetry 439

its appearances. (Filling in the mathematical details of these claims is a
lengthy project that we will not undertake.)
We can regard a BRST transformation as infinitesimal, and hence con-
struct the associated Noether current via the standard formula

jμB(x) =
∑
I
∂L
∂(∂μΦI(x))
δBΦI(x), (74.25)
where ΦI(x) stands for all the fields, including the matter (scalar and/or
spinor), gauge, ghost, antighost, and auxiliary fields. We can then define
the BRST charge

QB=
∫
d^3 xjB^0 (x). (74.26)
If we think ofca(x) and ̄ca(x) as independent hermitian fields, thenQBis
hermitian. The BRST charge generates a BRST transformation,

i[QB,Aaμ(x)] =Dμabcb(x), (74.27)
i{QB,ca(x)}=−^12 gfabccb(x)cc(x), (74.28)
i{QB, ̄ca(x)}=Ba(x), (74.29)
i[QB,Ba(x)] = 0, (74.30)
i[QB,φi(x)]±=igca(x)(TRa)ijφj(x). (74.31)
where{A,B}=AB+BAis the anticommutator, and [,]±is the commu-
tator ifφiis a scalar field, and the anticommutator ifφiis a spinor field.
Also, since the BRST transformation of a BRST transformation is zero,QB
must benilpotent,
Q^2 B= 0. (74.32)
Eq. (74.32) has far-reaching consequences. In order for it to be satisfied,
many states must be annihilated byQB; such states are said to be in the
kernelofQB. A state|ψ〉which is annihilated byQBmay take the form
ofQBacting on some other state; such states are said to be in theimage
ofQB. There may be some states in the kernel ofQBthat are not in the
image; such states are said to be in thecohomology ofQB. Two states in
the cohomology ofQBare identified if their difference is in the image; that
is, ifQB|ψ〉= 0 but|ψ〉6=QB|χ〉for any state|χ〉, and if|ψ′〉=|ψ〉+QB|ζ〉
for some state|ζ〉, then we identify|ψ〉and|ψ′〉as a single element of the
cohomology ofQB.
Note any state in the image ofQBhas zero norm, since if|ψ〉=QB|χ〉,
then〈ψ|ψ〉=〈ψ|QB|χ〉= 0. (Here we have used the hermiticity ofQBto
conclude thatQB|ψ〉= 0 implies〈ψ|QB= 0.)

74: BRST Symmetry 440

Now consider starting at some initial time with a normalizedstate|ψ〉
in the cohomology:〈ψ|ψ〉= 1,QB|ψ〉= 0,|ψ〉6=QB|χ〉. (This last equation
is actually redundant, because if|ψ〉=QB|χ〉for some state|χ〉, then|ψ〉
has zero norm.) SinceLis BRST invariant, the hamiltonian that we derive
from it must commute with the BRST charge: [H,QB] = 0. Thus, an
initial state|ψ〉that is annihilated byQBmust still be annihilated by it at
later times, sinceQBe−iHt|ψ〉=e−iHtQB|ψ〉= 0. Also, since unitary time
evolution does not change the norm of a state, the time-evolved state must
still be in the cohomology.
We now claim thatthe physical states of the theory correspond to the
cohomology ofQB. We have already shown that if we start with a state
in the cohomology, it remains in the cohomology under time evolution.
Consider, then, an initial state of widely separated wave packets of incoming
particles. According to our discussion in section 5, we can treat these states
as being created by the appropriate Fourier modes of the fields, and ignore
interactions. We will suppress the group index (because it plays no essential
role when interactions can be neglected) and write the mode expansions

Aμ(x) =
∑
λ=>,<,
+,−
∫
dk ̃
[
εμλ∗(k)aλ(k)eikx+εμλ(k)a†λ(k)e−ikx
]
, (74.33)
c(x) =
∫
dk ̃
[
c(k)eikx+c†(k)e−ikx
]
, (74.34)
c ̄(x) =
∫
dk ̃
[
b(k)eikx+b†(k)e−ikx
]
, (74.35)
φ(x) =
∫
dk ̃
[
aφ(k)eikx+a†φ(k)e−ikx
]
, (74.36)
Here, for maximum simplicity, we have takenφ(x) to be a real scalar field.
(This is possible if R is a real representation.) In eq. (74.33), we have
included four polarization vectors that span four-dimensional spacetime.
Forkμ= (ω,k) =ω(1, 0 , 0 ,1), we choose these four polarization vectors to
be

εμ>(k) =√^12 (1, 0 , 0 ,1),
εμ<(k) =√^12 (1, 0 , 0 ,−1),
εμ+(k) =√^12 (0, 1 ,−i,0),
εμ−(k) =√^12 (0, 1 ,+i,0). (74.37)
The first two of these,>and<, are lightlike vectors;εμ>(k) is parallel to
kμ, andεμ<(k) is spatially opposite. The latter two, + and−, are spacelike

74: BRST Symmetry 441

and transverse: they correspond to physical photon polarizations of definite
helicity.
We setg= 0, plug eqs. (74.33–74.36) into eqs. (74.27–74.31), and use
eq. (74.23) to eliminate the auxiliary field. Matching coefficients ofe−ikx,
we find

[QB,a†λ(k)] =
√
2 ω δλ>c†(k), (74.38)
{QB,c†(k)}= 0, (74.39)
{QB,b†(k)}=ξ−^1
√
2 ω a†<(k), (74.40)
[QB,a†φ(k)] = 0. (74.41)
Consider a normalized state|ψ〉in the cohomology:〈ψ|ψ〉= 1,QB|ψ〉= 0.
Eq. (74.38) tells us that if we add a photon with the unphysical polarization

by acting on|ψ〉witha†>(k), then this state is not annihilated byQB;
hence the statea†>(k)|ψ〉is not in the cohomology. Eq. (74.40) tells us that
the statea†<(k)|ψ〉is proportional toQBb†(k)|ψ〉; hence the statea†<(k)|ψ〉
is also not in the cohomology. On the other hand, the statesa†+(k)|ψ〉and
a†−(k)|ψ〉are annihilated byQB, but they cannot be written asQBacting
on some other state; hence these statesarein the cohomology. Also, by
similar reasoning, the state with one extraφparticle,a†φ(k)|ψ〉, is in the
cohomology.
Eq. (74.38) tells us that if we add a ghost particle by acting on |ψ〉
withc†(k), then this state is proportional toQBa†>(k)|ψ〉; hence the state
c†(k)|ψ〉is not in the cohomology. Eq. (74.40) tells us that if we add an
antighost particle by acting on|ψ〉withb†(k), then this state is not anni-
hilated byQB; hence the stateb†(k)|ψ〉is also not in the cohomology.
We conclude that the only particle creation operators that do not take
a state out of the cohomology area†φ(k),a†+(k), anda†−(k). Of course, it
is precisely these operators that create the expected physical particles.
Finally, we note that the vacuum| 0 〉must be in the cohomology, because
it is the unique state with zero energy and positive norm.
Thus we can conclude that we can build an initial state of widely sep-
arated particles that is in the cohomology only if we do not include any
ghost or antighost particles, or photons with polarizations other than +
and−. Since a state in the cohomology must evolve to another statein the
cohomology, no ghosts, antighosts, or unphysically polarized photons can
be produced in the scattering process.

Reference Notes
A detailed treatment of BRST symmetry can be found inWeinberg II.

74: BRST Symmetry 442

Problems
74.1) The creation operator for a photon of positive helicity can be written
as
a†+(k) =−iεμ+∗(k)

∫
d^3 x e+ikx
↔
∂ 0 Aμ(x). (74.42)
Consider the statea†+(k)|ψ〉, where|ψ〉is in the BRST cohomology.
Define a gauge-transformed polarization vector
̃εμ+(k) =εμ+(k) +ckμ, (74.43)
wherecis a constant, and a corresponding creation operator ̃a†+(k).
Show that
̃a†+(k)|ψ〉=a†+(k)|ψ〉+QB|χ〉, (74.44)
which implies that ̃a†+(k)|ψ〉anda†+(k)|ψ〉represent the same element
of the cohomology, and hence are physically equivalent. Find the state
|χ〉.
75: Chiral Gauge Theories and Anomalies 443

75 Chiral Gauge Theories and Anomalies (70, 72)
Prerequisite: 70, 72
So far, we have only discussed gauge theories with Dirac fermion fields.
Recall that a Dirac field Ψ can be written in terms of two left-handed Weyl
fieldsχandξas

Ψ =
(
χ
ξ†
)
. (75.1)

If Ψ is in a representation R of the gauge group, thenχandξ†must be as
well. Equivalently,χmust be in the representation R, andξmust be in the
complex conjugate representationR. (For an abelian theory, this means
that if Ψ has charge +Q, thenχhas charge +Qandξhas charge−Q.)
Thus a Dirac field in a representation R is equivalent to two left-handed
Weyl fields, one in R and one inR.
If the representation R is real, then we can have a Majorana field

Ψ =
(
ψ
ψ†
)
(75.2)
instead of a Dirac field; the left-handed Weyl fieldψand and its hermitian
conjugateψ†are both in the representation R. Thus a Majorana field in a
real representation R is equivalent to a single left-handedWeyl field in R.
Now suppose that we have a single left-handed Weyl fieldψin acomplex
representation R. Such a gauge theory is automatically parity violating
(because the right-handed hermitian conjugate of the left-handed Weyl field
is in an inequivalent represetnation of the gauge group), and is said to be
chiral. The lagrangian is

L=iψ†σ ̄μDμψ−^14 FaμνFμνa , (75.3)
whereDμ=∂μ−igAaμTRa. SinceTRais a hermitian matrix (even when R
is a complex representation),iψ†σ ̄μDμψis hermitian (up to a total diver-
gence, as usual). We cannot include a mass term forψ, though, because
ψψtransforms as R⊗R, and R⊗R does not contain a singlet if R is
complex. Thus,ψψis not gauge invariant. But without a mass term, this
lagrangian would appear to possess all the required properties: Lorentz
invariance, gauge invariance, and no terms with coefficientswith negative
mass dimension.
However, it turns out that most chiral gauge theories do not exist as
quantum field theories; they areanomalous. The problem can ultimately
be traced back to the functional measure for the fermion field; it turns out

75: Chiral Gauge Theories and Anomalies 444

that this measure is, in general, not gauge invariant. We will explore this
surprising fact in section 77.
For now we will content ourselves with analyzing Feynman diagrams.
We will find an insuperable problem with gauge invariance at the one-loop
level that afflicts most chiral gauge theories.
We will work with the simplest possible example: a U(1) theory with a
single Weyl fieldψwith charge +1. The lagrangian is

L=iψ† ̄σμ(∂μ−igAμ)ψ−^14 FμνFμν. (75.4)
We can use the following trick to write this theory in terms ofa Dirac field
Ψ. We note that

PLΨ =
(
ψ
0
)
, (75.5)
wherePL=^12 (1−γ 5 ) is the left-handed projection matrix, does not involve
the right-handed components of Ψ. Then we can write eq. (75.4) as

L=iΨγμ(∂μ−igAμ)PLΨ−^14 FμνFμν, (75.6)
and treat Ψ as a Dirac field when we derive the Feynman rules.
To better understand the physical consequences of eq. (75.5), consider
the case of a free field. The mode expansion is

PLΨ(x) =
∑
s=±
∫
dp ̃
[
bs(p)PLus(p)eipx+d†s(p)PLvs(p)e−ipx
]
. (75.7)

For a massless field, we learned in section 38 that PLu+(p) = 0 and
PLv−(p) = 0. Thus we can write eq. (75.7) as

PLΨ(x) =
∫
dp ̃
[
b−(p)u−(p)eipx+d†+(p)v+(p)e−ipx
]
. (75.8)

Eq. (75.8) shows us that there are only two kinds of particlesassociated with
this field (as opposed to four with a Dirac field): b†−(p) creates a particle
with charge +1 and helicity− 1 /2, andd†+(p) creates a particle with charge
−1 and helicity +1/2. In this theory, charge and spin are correlated.
We can easily read the Feynman rules off of eq. (75.6). In particular,
the fermion propagator in momentum space is−PL/p/p^2 , and the fermion–
fermion–photon vertex isigγμPL.
When we go to evaluate loop diagrams, we need a method of regulat-
ing the divergent integrals. However, our usual choice, dimensional reg-
ularization, is problematic, due to the close connection betweenγ 5 and
four-dimensional spacetime. In particular, in four dimensions we have

Tr[γ 5 γμγνγργσ] =− 4 iεμνρσ, (75.9)
75: Chiral Gauge Theories and Anomalies 445

k l k
k+l
Figure 75.1: The one-loop and counterterm corrections to the photon prop-
agator.

whereε^0123 = +1. It is not obvious what should be done with this formula
inddimensions. One possibility is to taked >4 and defineγ 5 ≡iγ^0 γ^1 γ^2 γ^3.
Then eq. (75.9) holds, but with each of the four vector indices restricted to
span 0, 1, 2, 3. We also have{γμ,γ 5 }= 0 forμ= 0, 1 , 2 ,3, but [γμ,γ 5 ] = 0
forμ >3. This approach is workable, but cumbersome in practice.
It is therefore tempting to abandon dimensional regularization in favor
of, say, Pauli–Villars regularization, which involves thereplacement

PL
p/
p^2
→PL
(
−p/
p^2
−
−p/+ Λ
p^2 + Λ^2
)
. (75.10)

Pauli–Villars regularization is equivalent to adding an extra fermion field
with mass Λ, and a propagator with the wrong sign (corresponding to
changing the signs of the kinetic and mass terms in the lagrangian). But,
a Dirac field with a chiral coupling to the gauge field cannot have a mass,
since the mass term would not be gauge invariant. So, in a chiral gauge
theory, Pauli–Villars regularization violates gauge invariance, and hence is
unacceptable.
Given the difficulty with regulating chiral gauge theories (which is a
hint that they may not make sense), we will sidestep the issuefor now, and
see what we can deduce about loop diagrams without a regulator in place.
Consider the correction to the photon propagator, shown in fig. (75.1).
We have

iΠμν(k) = (−1)(ig)^2
(
1
i
) 2 ∫ d (^4) ℓ
(2π)^4
Nμν
(ℓ+k)^2 ℓ^2
−i(Z 3 −1)(k^2 gμν−kμkν) +O(g^4 ), (75.11)
where the numerator is
Nμν= Tr[PL(/ℓ+/k)γμPLPL/ℓγνPL]. (75.12)
We havePL^2 =PLandPLγμ=γμPR(and hencePLγμγν=γμγνPL), and so
all thePL’s in eq. (75.12) can be collapsed into just one; this is generically

75: Chiral Gauge Theories and Anomalies 446

true along any fermion line. Thus we have

Nμν= Tr[(/ℓ+/k)γμ/ℓγνPL]. (75.13)
The term in eq. (75.13) withPL→^12 simply yields half the result that we
get in spinor electrodynamics with a Dirac field.
The term in eq. (75.13) withPL→ −^12 γ 5 , on the other hand, yields a
vanishing contribution to Πμν(k). To see this, first note that

Nμν → −^12 Tr[(/ℓ+/k)γμ/ℓγνγ 5 ]
= 2iεαμβν(ℓ+k)αℓβ
= 2iεαμβνkαℓβ. (75.14)
Thus we have

Πμν(k) =^12 Πμν(k)Dirac− 2 g^2 εαμβνkα
∫
d^4 ℓ
(2π)^4
ℓβ
(ℓ+k)^2 ℓ^2
−(Z 3 −1)(k^2 gμν−kμkν) +O(g^4 ). (75.15)
The integral is logarithmically divergent. But, it carriesa single vector
indexβ, and the only vector it depends on isk. Therefore, any Lorentz-
invariant regularization must yield a result that is proportional tokβ. This
then vanishes when contracted withεαμβνkα. We therefore conclude that,
at the one-loop level, the contribution to Πμν(k) of a single charged Weyl
field is half that of a Dirac field. This is physically reasonable, since a Dirac
field is equivalent to two charged Weyl fields.
Nothing interesting happens in the one-loop corrections tothe fermion
propagator, or the fermion–fermion–photon vertex. There is simply an
extra factor ofPLalong the fermion line, which can be moved to the far
right. Except for this factor, the results exactly duplicate those of spinor
electrodynamics.
All of this implies that a single Weyl field makes half the contribution of
a Dirac field to the leading term in the beta function for the gauge coupling.
Next we turn to diagrams with three external photons, and no external
fermions, shown in fig. (75.2). In spinor electrodynamics, the fact that the
vector potential is odd under charge conjugation implies that the sum of
these diagrams must vanish; see problem 58.2. For the present case of a
single Weyl field, there is no charge-conjugation symmetry,and so we must
evaluate these diagrams.
The second diagram in fig. (75.2) is the same as the first, withp↔q
andμ↔ν. Thus we have

iVμνρ(p,q,r) = (−1)(ig)^3
(
1
i
) 3 ∫ d (^4) ℓ
(2π)^4
Nμνρ
(ℓ−p)^2 ℓ^2 (ℓ+q)^2

75: Chiral Gauge Theories and Anomalies 447

p
μ
ν
q
ρ
r
p
μ
ν
q
ρ
r
l q
l l
l+q
l p l+p
Figure 75.2: One-loop contributions to the three-photon vertex.
+ (p,μ↔q,ν) +O(g^5 ), (75.16)
where
Nμνρ= Tr[(−/ℓ+/p)γμ(−/ℓ)γν(−/ℓ−/q)γρPL]. (75.17)

The term in eq. (75.17) withPL→^12 simply yields half the result that we
get in spinor electrodynamics with a Dirac field, which givesa vanishing
contribution toVμνρ(p,q,r). Hence, we can make the replacementPL→
−^12 γ 5 in eq. (75.17). Then, after cancelling some minus signs, we have

Nμνρ→^12 Tr[(/ℓ−p/)γμ/ℓγν(/ℓ+/q)γργ 5 ]. (75.18)
We would now like to verify thatVμνρ(p,q,r) is gauge invariant. We
should have

pμVμνρ(p,q,r) = 0, (75.19)
qνVμνρ(p,q,r) = 0, (75.20)
rρVμνρ(p,q,r) = 0. (75.21)
Let us first check the last of these. From eq. (75.16) we find

rρVμνρ(p,q,r) =ig^3
∫
d^4 ℓ
(2π)^4
rρNμνρ
(ℓ−p)^2 ℓ^2 (ℓ+q)^2
+ (p,μ↔q,ν) +O(g^5 ), (75.22)
where
rρNμνρ=^12 Tr[(/ℓ−p/)γμ/ℓγν(/ℓ+/q)rργργ 5 ]. (75.23)

It will be convenient to use the cyclic property of the trace to rewrite
eq. (75.23) as

rρNμνρ=^12 Tr[/ℓγν(/ℓ+/q)rργρ(/ℓ−p/)γμγ 5 ]. (75.24)
75: Chiral Gauge Theories and Anomalies 448

To simplify eq. (75.24), we writerργρ= /r=−(/q+/p) =−(/ℓ+/q) + (/ℓ−p/).
Then

(/ℓ+/q)rργρ(/ℓ−p/) = (/ℓ+/q)[−(/ℓ+/q) + (/ℓ−p/)](/ℓ−p/)
= (ℓ+q)^2 (/ℓ−p/)−(ℓ−p)^2 (/ℓ+/q). (75.25)
Now we have

rρNμνρ=^12 (ℓ+q)^2 Tr[/ℓγν(/ℓ−p/)γμγ 5 ]−^12 (ℓ−p)^2 Tr[/ℓγν(/ℓ+/q)γμγ 5 ]
=− 2 iεανβμ
[
(ℓ+q)^2 ℓα(ℓ−p)β−(ℓ−p)^2 ℓα(ℓ+q)β
]
= +2iεανβμ
[
(ℓ+q)^2 ℓαpβ+ (ℓ−p)^2 ℓαqβ
]
(75.26)
Putting eq. (75.26) into eq. (75.22), we get

rρVμνρ(p,q,r) =− 2 g^3 εανβμ
∫ d (^4) ℓ
(2π)^4
[
ℓαpβ
ℓ^2 (ℓ−p)^2

+
ℓαqβ
ℓ^2 (ℓ+q)^2
]
+ (p,μ↔q,ν) +O(g^5 ), (75.27)
Consider the first term in the integrand. Because the only four-vector
that it depends on isp, any Lorentz-invariant regularization of its integral
must yield a result proportional topαpβ. Similarly, any Lorentz-invariant
regularization of the integral of the second term must yielda result pro-
portional toqαqβ. Bothpαpβandqαqβvanish when contracted withεμανβ.
Therefore, we have shown that

rρVμνρ(p,q,r) = 0, (75.28)
as required by gauge invariance.
It might seem that now we are done: we can invoke symmetry among
the external lines to conclude that we must also havepμVμνρ(p,q,r) = 0
andqνVμνρ(p,q,r) = 0. However, eq. (75.16) is notmanifestly symmetric
on the exchanges (p,μ↔r,ρ) and (q,ν↔r,ρ). So it still behooves us to
compute eitherpμVμνρ(p,q,r) orqνVμνρ(p,q,r).
From eq. (75.16) we find

pμVμνρ(p,q,r) =ig^3
∫ d (^4) ℓ
(2π)^4
pμNμνρ
(ℓ−p)^2 ℓ^2 (ℓ+q)^2

(p,μ↔q,ν) +O(g^5 ), (75.29)
where
pμNμνρ=^12 Tr[(/ℓ−p/)pμγμ/ℓγν(/ℓ+/q)γργ 5 ]. (75.30)
75: Chiral Gauge Theories and Anomalies 449

To simplify eq. (75.30), we writepμγμ= /p=−(/ℓ−p/) + /ℓ. Then

(/ℓ−p/)pμγμ/ℓ= (/ℓ−p/)[−(/ℓ−p/) + /ℓ]/ℓ
= (ℓ−p)^2 /ℓ−ℓ^2 (/ℓ−p/). (75.31)
Now we have

pμNμνρ=^12 (ℓ−p)^2 Tr[/ℓγν(/ℓ+/q)γργ 5 ]−^12 ℓ^2 Tr[(/ℓ−p/)γν(/ℓ+/q)γργ 5 ]
=− 2 iεανβρ
[
(ℓ−p)^2 ℓαqβ−ℓ^2 (ℓ−p)α(ℓ+q)β
]
=− 2 iεανβρ
[
(ℓ−p)^2 ℓαqβ−ℓ^2 (ℓ−p)α(ℓ−p+p+q)β
]
=− 2 iεανβρ
[
(ℓ−p)^2 ℓαqβ−ℓ^2 (ℓ−p)α(p+q)β
]
. (75.32)

Putting eq. (75.32) into eq. (75.29), we get

pμVμνρ(p,q,r) = 2g^3 εανβρ
∫ d (^4) ℓ
(2π)^4

[ ℓ
αqβ
ℓ^2 (ℓ+q)^2
−
(ℓ−p)α(p+q)β
(ℓ−p)^2 (ℓ+q)^2
]
+ (p,μ↔q,ν) +O(g^5 ), (75.33)
The first term on the right-hand side of eq. (75.33) must vanish, because
any Lorentz-invariant regularization of the integral mustyield a result pro-
portional toqαqβ, and this vanishes when contracted withεανβρ.
As for the second term, we can shift the loop momentum fromℓtoℓ+p,
which results in
(ℓ−p)α(p+q)β
(ℓ−p)^2 (ℓ+q)^2

→
ℓα(p+q)β
ℓ^2 (ℓ+p+q)^2
. (75.34)
We can now use Lorentz invariance to argue that the integral of the right-
hand side of eq. (75.34) must yield something proportional to (p+q)α(p+q)β;
this vanishes when contracted with withεανβρ. Thus, we have shown that
pμVμνρ(p,q,r) = 0, as required by gauge invariance, provided that the
shift of the loop momentum did not change the value of the integral. This
would of course be true if the integral was convergent. Instead, however,
the integral is linearly divergent, and so we must be more careful.
Consider a one-dimensional example of a linearly divergentintegral: let

I(a)≡
∫+∞
−∞
dxf(x+a), (75.35)
wheref(±∞) =c±, withc+andc−two finite constants. If the integral con-
verged, thenI(a) would be independent ofa. In the present case, however,

75: Chiral Gauge Theories and Anomalies 450

we can Taylor expandf(x+a) in powers ofa, and note thatf(±∞) =c±
implies that every derivative off(x) vanishes atx=±∞. Thus we have

I(a) =
∫+∞
−∞
dx
[
f(x) +af′(x) +^12 a^2 f′′(x) +...
]
=I(0) +a(c+−c−). (75.36)
We see thatI(a) isnot independent ofa. Furthermore, even if we cannot
assign a definite value toI(0) (because the integral is divergent), wecan
assign a definite value to the difference

I(a)−I(0) =a(c+−c−). (75.37)
Now let us return to eqs. (75.33) and (75.34). Define
fα(ℓ)≡
ℓα
ℓ^2 (ℓ+p+q)^2
. (75.38)
Using Lorentz invariance, we can argue that
∫
d^4 ℓ
(2π)^4
fα(ℓ) =A(p+q)α, (75.39)

whereAis a scalar that will depend on the regularization scheme. Now
consider

fα(ℓ−p) =fα(ℓ)−pβ
∂
∂ℓβ
fα(ℓ) +.... (75.40)
The integral of the first term on the right-hand side of eq. (75.40) is given
by eq. (75.39). The integrals of the remaining terms can be converted to
surface integrals at infinity. Only the second term in eq. (75.40) falls off
slowly enough to contribute. To determine the value of its integral, we
make a Wick rotation to euclidean space, which yields a factor of ias
usual; then we have

∫ d (^4) ℓ
(2π)^4

∂
∂ℓβ
fα(ℓ) =ilim
ℓ→∞
∫ dS
β
(2π)^4
fα(ℓ), (75.41)
wheredSβ=ℓ^2 ℓβdΩ is a surface-area element, anddΩ is the differential
solid angle in four dimensions. We thus find
∫
d^4 ℓ
(2π)^4

∂
∂ℓβ
fα(ℓ) =ilim
ℓ→∞
∫
dΩ
(2π)^4
ℓβℓα
(ℓ+p+q)^2
=i
Ω 4
(2π)^4
1
4
gαβ
=
i
32 π^2
gαβ, (75.42)
75: Chiral Gauge Theories and Anomalies 451

where we used Ω 4 = 2π^2. Combining eqs. (75.38–75.42), we find

∫ d (^4) ℓ
(2π)^4
(ℓ−p)α
(ℓ−p)^2 (ℓ+q)^2
=A(p+q)α−
i
32 π^2
pα. (75.43)
Using this in eq. (75.33), we find
pμVμνρ(p,q,r) =
ig^3
16 π^2
εανβρpα(p+q)β+ (p,μ↔q,ν) +O(g^5 )

=
ig^3
8 π^2
εανβρpαqβ+O(g^5 ). (75.44)
An exactly analogous calculation results in

qνVμνρ(p,q,r) =
ig^3
8 π^2
εαρβμqαpβ+O(g^5 ). (75.45)
Eqs. (75.44) and (75.45) show that the three-photon vertex isnot gauge
invariant. SincerρVμνρ(p,q,r) = 0, eqs. (75.44) and (75.45) also show that
the three-photon vertex does not exhibit the expected symmetry among
the external lines.
This is a puzzle, because the only asymmetric aspects of the diagrams in
fig. (75.2) are the momentum labels on theinternallines. The resolution of
the puzzle lies in the fact that the integral in eq. (75.16) islinearly divergent,
and so shifting the loop momentum changes its value. To account for this,
let us writeVμνρ(p,q,r) withℓreplaced withℓ+a, whereais an arbitrary
linear combination ofpandq. We define

Vμνρ(p,q,r;a)≡^12 ig^3
∫
d^4 ℓ
(2π)^4
Tr[(/ℓ+a−p/)γμ(/ℓ+a)γν(/ℓ+a+/q)γργ 5 ]
(ℓ+a−p)^2 (ℓ+a)^2 (ℓ+a+q)^2
+ (p,μ↔q,ν) +O(g^5 ). (75.46)
Our previous expression, eq. (75.16), corresponds toa= 0. The integral
in eq. (75.46) is linearly divergent, and so we can express the difference
betweenVμνρ(p,q,r;a) andVμνρ(p,q,r; 0) as a surface integral. Let us
write

Vμνρ(p,q,r;a) =^12 ig^3 Iαβγ(a) Tr[γαγμγβγνγγγργ 5 ]
+ (p,μ↔q,ν) +O(g^5 ), (75.47)
where

Iαβγ(a)≡
∫
d^4 ℓ
(2π)^4
(ℓ+a−p)α(ℓ+a)β(ℓ+a−q)γ
(ℓ+a−p)^2 (ℓ+a)^2 (ℓ+a+q)^2
. (75.48)
75: Chiral Gauge Theories and Anomalies 452

Then we have

Iαβγ(a)−Iαβγ(0) =aδ
∫ d (^4) ℓ
(2π)^4

∂
∂ℓδ
[(ℓ−p)
αℓβ(ℓ−q)γ
(ℓ−p)^2 ℓ^2 (ℓ+q)^2
]
=iaδlim
ℓ→∞
∫
dΩ
(2π)^4
ℓδ(ℓ−p)αℓβ(ℓ−q)γ
(ℓ−p)^2 (ℓ+q)^2
=iaδ
Ω 4
(2π)^4
1
24
(
gδαgβγ+gδβgγα+gδγgαβ
)
=
i
192 π^2
(
aαgβγ+aβgγα+aγgαβ
)
. (75.49)

Using this in eq. (75.47), we get contractions of the formgαβγαγμγβ= 2γμ.
The three terms in eq. (75.49) all end up contributing equally, and after
using eq. (75.9) to compute the trace, we find

Vμνρ(p,q,r;a)−Vμνρ(p,q,r; 0) =−
ig^3
16 π^2
εμνρβaβ
+ (p,μ↔q,ν) +O(g^5 ). (75.50)
Since the Levi-Civita symbol is antisymmetric onμ↔ν, only the part of
athat is antisymmetric onp↔qcontributes toVμνρ(p,q,r;a). Therefore
we will seta=c(p−q), wherecis a numerical constant. Then we have

Vμνρ(p,q,r;a)−Vμνρ(p,q,r; 0) =−
ig^3
8 π^2
cεμνρβ(p−q)β+O(g^5 ). (75.51)
Using this, along with eqs. (75.28), (75.44), and (75.45), and making some
simplifying rearrangements of the indices and momenta on the right-hand
sides (usingp+q+r= 0), we find

pμVμνρ(p,q,r;a) =−
ig^3
8 π^2
(1−c)ενραβqαrβ+O(g^5 ), (75.52)
qνVμνρ(p,q,r;a) =−
ig^3
8 π^2
(1−c)ερμαβrαpβ+O(g^5 ), (75.53)
rρVμνρ(p,q,r;a) =−
ig^3
8 π^2
(2c)εμναβpαqβ+O(g^5 ). (75.54)
We see that choosingc= 1 removes the anomalous right-hand side from
eqs. (75.52) and (75.53), but it then necessarily appears ineq. (75.54). Chos-
ingc=^13 restores symmetry among the external lines, but now all three
right-hand sides are anomalous. (This is what results from dimensional reg-
ularization of this theory withγ 5 =iγ^0 γ^1 γ^2 γ^3 .) We have therefore failed to
construct a gauge-invariant U(1) theory with a single charged Weyl field.

75: Chiral Gauge Theories and Anomalies 453

Consider now a U(1) gauge theory with several left-handed Weyl fields
ψi, with chargesQi, so that the covariant derivative ofψiis (∂μ−igQiAμ)ψi.
Then each of these fields circulates in the loop in fig. (75.2),and each vertex
has an extra factor ofQi. The right-hand sides of eqs. (75.52–75.54) are
now multiplied by
∑
iQ
3
i. And if

∑
iQ
3
i happens to be zero, then gauge
invariance is restored! The simplest possibility is to havetheψ’s come in
pairs with equal and opposite charges. (In this case, they can be assembled
into Dirac fields.) But there are other possibilities as well: for example,
one field with charge +2 and eight with charge−1. Such a gauge theory
is still chiral, but it isanomaly free. (It could be that further obstacles to
gauge invariance arise with more external photons and/or more loops, but
this turns out not to be the case. We will discuss this in section 77.)
All of this has a straightforward generalization to nonabelian gauge
theories. Suppose we have a single Weyl field in a (possibly reducible)
representation R of the gauge group. Then we must attach an extra factor
of Tr(TRaTRbTRc) to the first diagram in fig. (75.2), and a factor of Tr(TRaTRcTRb)
to the second; here the group indiciesa,b,cgo along with the momenta
p,q,r, respectively. Repeating our analysis shows that the diagrams with
PL →^12 come with an extra factor of^12 Tr([TRa,TRb]TRc) = i 2 T(R)fabcTRc;
these contribute to the renormalization of the tree-level three-gluon vertex.
Diagrams withPL→−^12 γ 5 come with an extra factor of

1
2 Tr({T
a
R,T
b
R}T
c
R) =A(R)d
abc. (75.55)
Heredabcis a completely symmetric tensor that is independent of the rep-
resentation, andA(R) is theanomaly coefficientof R, introduced in sec-
tion 70. In order for this theory to exist, we must haveA(R) = 0. As
shown in section 70,A(R) =−A(R); thus a theory whose left-handed Weyl
fields come in R⊕R pairs is automatically anomaly free (as is one whose
Weyl fields are all in real representations). Otherwise, we must arrange
the cancellation by hand. For SU(2) and SO(N), all representations have
A(R) = 0. For SU(N) withN >3, the fundamental representation has
A(N) = 1, and most complex SU(N) representations R haveA(R) 6 = 0. So
the cancellation is nontrivial.
We mention in passing two other kinds of anomalies: if we couple our
theory to gravity, we can draw a triangle diagram with two gravitons and
one gauge boson. This diagram violates general coordinate invariance (the
gauge symmetry of gravity). If the gauge boson is from a nonabelian group,
the diagram is accompanied by a factor of TrTRa= 0, and so there is no
anomaly. If the gauge boson is from a U(1) group, the diagram is accom-
panied by a factor of

∑
iQi, and this must vanish to cancel the anomaly.
There is also aglobal anomalythat afflicts theories with an odd number
of Weyl fermions in a pseudoreal representation, such as thefundamental

75: Chiral Gauge Theories and Anomalies 454

representation of SU(2). The global anomaly cannot be seen in perturba-
tion theory; we will discuss it briefly in section 77.

Reference Notes
Discussions of anomalies emphasizing different aspects canbe found in
Georgi,Peskin & Schroeder, andWeinberg I.

Problems
75.1) Consider a theory with a nonabelian gauge symmetry, and also a
U(1) gauge symmetry. The theory contains left-handed Weyl fields
in the representations (Ri,Qi), where Riis the representation of the
nonabelian group, andQiis the U(1) charge. Find the conditions for
this theory to be anomaly free.

76: Anomalies in Global Symmetries 455

76 Anomalies in Global Symmetries (75)
Prerequisite: 75
In this section we will study anomalies inglobalsymmetries that can arise
in gauge theories that are free of anomalies in thelocal symmetries (and
are therefore consistent quantum field theories). A phenomenological ap-
plication will be discussed in section 90.
The simplest example is electrodynamics with a massless Dirac field Ψ
with chargeQ= +1. The lagrangian is

L=iΨ /DΨ−^14 FaμνFμνa , (76.1)
where /D=γμDμandDμ=∂μ−igAμ. (We call the coupling constantg
rather thanebecause we are using this theory as a formal example rather
than a physical model.) We can write Ψ in terms of two left-handed Weyl
fieldsχandξvia

Ψ =
(
χ
ξ†
)
, (76.2)
whereχhas chargeQ= +1 andξhas chargeQ=−1. In terms ofχand
ξ, the lagrangian is

L=iχ†σ ̄μ(∂μ−igAμ)χ+iξ†σ ̄μ(∂μ+igAμ)ξ−^14 FaμνFμνa. (76.3)
The lagrangian is invariant under a U(1) gauge transformation

Ψ(x)→e−igΓ(x)Ψ(x), (76.4)
Ψ(x)→e+igΓ(x)Ψ(x), (76.5)
Aμ(x)→Aμ(x)−∂μΓ(x). (76.6)
In terms of the Weyl fields, eqs. (76.4) and (76.5) become

χ(x)→e−igΓ(x)χ(x), (76.7)
ξ(x)→e+igΓ(x)ξ(x). (76.8)
Because the fermion field is massless, the lagrangian is alsoinvariant under
a global symmetry in whichχandξtransform with the same phase,

χ(x)→e+iαχ(x), (76.9)
ξ(x)→e+iαξ(x). (76.10)
76: Anomalies in Global Symmetries 456

In terms of Ψ, this is

Ψ(x)→e−iαγ^5 Ψ(x), (76.11)
Ψ(x)→Ψ(x)e−iαγ^5. (76.12)
This is calledaxial U(1) symmetry, because the associated Noether current

jAμ(x)≡Ψ(x)γμγ 5 Ψ(x) (76.13)
is an axial vector (that is, its spatial part is odd under parity). Noether’s
theorem leads us to expect that this current is conserved:∂μjAμ= 0. How-
ever, in this section we will show that the axial current actually has an
anomalous divergence,

∂μjAμ=−
g^2
16 π^2
εμνρσFμνFρσ. (76.14)
We will see in section 77 that eq. (76.14) is exact; there are no higher-order
corrections.
We will demonstrate eq. (76.14) by making use of our results in section

Consider the matrix element〈p,q|jρA(z)| 0 〉, where〈p,q|is a state of two
outgoing photons with four-momentapandq, and polarization vectorsεμ
andε′ν, respectively. (We omit the helicity label, which will playno essential
role.) Using the LSZ formula for photons (see section 67), wehave
〈p,q|jAρ(z)| 0 〉= (ig)^2 εμε′ν
∫
d^4 xd^4 y e−i(px+qy)〈 0 |Tjμ(x)jν(y)jρA(z)| 0 〉,
(76.15)
where
jμ(x)≡Ψ(x)γμΨ(x) (76.16)

is the Noether current corresponding to the U(1) gauge symmetry. Since
bothjμ(x) andjμA(x) are Noether currents, we expect the Ward identities

∂
∂xμ
〈 0 |Tjμ(x)jν(y)jρA(z)| 0 〉= 0, (76.17)
∂
∂yν
〈 0 |Tjμ(x)jν(y)jρA(z)| 0 〉= 0, (76.18)
∂
∂zρ
〈 0 |Tjμ(x)jν(y)jρA(z)| 0 〉= 0, (76.19)
to be satisfied. Note that there are no contact terms in eqs. (76.17–76.19),
because bothjμ(x) andjμA(x) are invariant under both U(1) transforma-
tions. If we use eq. (76.19) in eq. (76.15), we see that we expect

∂
∂zρ
〈p,q|jAρ(z)| 0 〉= 0. (76.20)
76: Anomalies in Global Symmetries 457

However, our experience in section 75 leads us to proceed more cautiously.
Let us defineCμνρ(p,q,r) via

(2π)^4 δ^4 (p+q+r)Cμνρ(p,q,r)
≡
∫
d^4 xd^4 y d^4 z e−i(px+qy+rz)〈 0 |Tjμ(x)jμ(y)jAρ(z)| 0 〉. (76.21)
Then we can rewrite eq. (76.15) as

〈p,q|jρA(z)| 0 〉=−g^2 εμε′νCμνρ(p,q,r)eirz
∣∣
∣r=−p−q. (76.22)
Taking the divergence of the current yields

〈p,q|∂ρjAρ(z)| 0 〉=−ig^2 εμε′νrρCμνρ(p,q,r)eirz
∣∣
∣
r=−p−q
. (76.23)
The expected Ward identities become

pμCμνρ(p,q,r) = 0, (76.24)
qνCμνρ(p,q,r) = 0, (76.25)
rρCμνρ(p,q,r) = 0. (76.26)
To check eqs. (76.24–76.26), we computeCμνρ(p,q,r) with Feynman dia-
grams. At the one-loop level, the contributing diagrams areexactly those
we computed in section 75, except that the three vertex factors are now
γμ,γν, andγργ 5 , instead ofigγμPL,igγνPL, andigγρPL. But, as we saw,
the threePL’s can be combined into just one at the last vertex, and then
this one can be replaced by−^12 γ 5. Thus, the vertex functioniVμνρ(p,q,r)
of section 75 is related toCμνρ(p,q,r) by

iVμνρ(p,q,r) =−^12 (ig)^3 Cμνρ(p,q,r) +O(g^5 ). (76.27)
In section 75, we saw that we could choose a regularization scheme that
preserved eqs. (76.24) and (76.25), but not also (76.26). For the theory of
this section, we definitely want to preserve eqs. (76.24) and(76.25), because
these imply conservation of the current coupled to the gaugefield, which is
necessary for gauge invariance. On the other hand, we are less enamored of
eq. (76.26), because it implies conservation of the currentfor a mere global
symmetry.
Using eq. (76.27) and our results from section 75, we find thatpreserving
eqs. (76.24) and (76.25) results in

rρCμνρ(p,q,r) =−
i
2 π^2
εμναβpαqβ+O(g^2 ) (76.28)
76: Anomalies in Global Symmetries 458

in place of eq. (76.26). Using this in eq. (76.23), we find

〈p,q|∂ρjρA(z)| 0 〉=−
g^2
2 π^2
εμναβpαqβεμε′νe−i(p+q)z+O(g^4 ). (76.29)
Now we come to the point. The right-hand side of eq. (76.29) isexactly
what we get in free-field theory for the matrix element of the right-hand
side of eq. (76.14). We conclude that eq. (76.14) is correct,up to possible
higher-order corrections.
In the next section, we will see that eq. (76.14) is exact.

Problems
76.1) Verify that the right-hand side of eq. (76.29) is exactly what we get
in free-field theory for the matrix element of the right-handside of
eq. (76.14).

77: Anomalies and the Path Integral for Fermions 459

77 Anomalies and the Path Integral for Fermions (76)
Fermions
Prerequisite: 76
In the last section, we saw that in a U(1) gauge theory with a massless
Dirac field Ψ with chargeQ= +1, the axial vector current

jAμ=Ψγμγ 5 Ψ, (77.1)
which should (according to Noether’s theorem) be conserved, actually has
an anomalous divergence,

∂μjAμ=−
g^2
16 π^2
εμνρσFμνFρσ. (77.2)
In this section, we will derive eq. (77.2) directly from the path integral,
using theFujikawa method. We will see that eq. (77.2) is exact; there are
no higher-order corrections.
We can also consider a nonabelian gauge theory with a massless Dirac
field Ψ in a (possibly reducible) representation R of the gauge group. In
this case, the triangle diagrams that we analyzed in the lastsection carry
an extra factor of Tr(TRaTRb) =T(R)δab, and we have

∂μjμA=−
g^2
16 π^2
T(R)εμνρσ∂[μAaν]∂[ρAaσ]+O(g^3 ), (77.3)
where∂[μAaν]≡∂μAaν−∂νAaμ. We expect the right-hand side of eq. (77.3)
to be gauge invariant (since this theory is free of anomaliesin the currents
coupled to the gauge fields); this suggests that we should have

∂μjμA=−
g^2
16 π^2
T(R)εμνρσFμνaFρσa , (77.4)
whereFμνa =∂μAaν−∂νAaμ+gfabcAbμAcν is the nonabelian field strength.
We will see that eq. (77.4) is correct, and that there are no higher-order
corrections.
We can write eq. (77.4) more compactly by using the matrix-valued
gauge field
Aμ≡TRaAaμ (77.5)

and field strength

Fμν=∂μAν−∂νAμ−ig[Aμ,Aν]. (77.6)
Then eq. (77.4) can be written as

∂μjAμ=−
g^2
16 π^2
εμνρσTrFμνFρσ. (77.7)
77: Anomalies and the Path Integral for Fermions 460

We now turn to the derivation of eqs. (77.2) and (77.7). We begin with
the path integral over the Dirac field, with the gauge field treated as a fixed
background, to be integrated later. We have

Z(A)≡
∫
DΨDΨeiS(A), (77.8)
where
S(A)≡

∫
d^4 xΨiD/Ψ (77.9)
is the Dirac action,iD/=iγμDμis the Dirac wave operator, and

Dμ=∂μ−igAμ (77.10)
is the covariant derivative. HereAμis either the U(1) gauge field, or the
matrix-valued nonabelian gauge field of eq. (77.5), depending on the theory
under consideration. Our notation allows us to treat both cases simultane-
ously.
We can formally evaluate eq. (77.8) as a functional determinant,

Z(A) = det(iD/). (77.11)
However, this expression is not useful without some form of regularization.
We will take up this issue shortly.
Now consider an axial U(1) transformation of the Dirac field,but with
a spacetime dependent parameterα(x):

Ψ(x)→e−iα(x)γ^5 Ψ(x), (77.12)
Ψ(x)→Ψ(x)e−iα(x)γ^5. (77.13)
We can think of eqs. (77.12) and (77.13) as a change of integration variable
in eq. (77.8); thenZ(A) should be independent ofα(x). The corresponding
change in the action is

S(A)→S(A) +
∫
d^4 x jAμ(x)∂μα(x). (77.14)
We can integrate by parts to write this as

S(A)→S(A)−
∫
d^4 x α(x)∂μjμA(x). (77.15)
If we assume that the measureDΨDΨ is invariant under the axial U(1)
transformation, then we have

Z(A)→
∫
DΨDΨeiS(A)e−i
∫
d^4 x α(x)∂μjAμ(x). (77.16)
77: Anomalies and the Path Integral for Fermions 461

This must be equal to the original expression forZ(A), eq. (77.8). This
implies that∂μjAμ(x) = 0 holds inside quantum correlation functions, up to
contact terms, as discussed in section 22.
However, the assumption that the measureDΨDΨ is invariant under
the axial U(1) transformation must be examined more closely. The change
of variable in eqs. (77.12) and (77.13) is implemented by thefunctional
matrix
J(x,y) =δ^4 (x−y)e−iα(x)γ^5. (77.17)

Because the path integral is over fermionic variables (rather than bosonic),
we get a jacobian factor of (detJ)−^1 (rather than detJ) for each of the
transformations in eqs. (77.12) and (77.13), so that we have

DΨDΨ→(detJ)−^2 DΨDΨ. (77.18)
Using log detJ= Tr logJ, we can write

(detJ)−^2 = exp
[
2 i
∫
d^4 xα(x) Trδ^4 (x−x)γ 5
]
, (77.19)
where the explicit trace is over spin and group indices. Likeeq. (77.11),
this expression is not useful without some form of regularization.
We could try to replace the delta-function with a gaussian; this is equiv-
alent to
δ^4 (x−y)→e∂
x^2 /M^2
δ^4 (x−y), (77.20)

whereMis a regulator mass that we would take to infinity at the end of the
calculation. However, the appearance of the ordinary derivative∂, rather
than the covariant derivative D, implies that eq. (77.20) is not properly
gauge invariant. So, another possibility is

δ^4 (x−y)→eD
(^2) x/M 2
δ^4 (x−y). (77.21)
However, eq. (77.21) presents us with a more subtle problem.Our regular-
ization scheme for eq. (77.19) should be compatible with ourregularization
scheme for eq. (77.11). It is not obvious whether or not eq. (77.21) meets
this criterion, becauseD^2 has no simple relation toiD/. To resolve this
issue, we use
δ^4 (x−y)→e(i /Dx)
(^2) /M 2
δ^4 (x−y) (77.22)
to regulate the delta function in eq. (77.19).
To evaluate eq. (77.22), we write the delta function on the right-hand
side of eq. (77.22) as a Fourier integral,
δ^4 (x−y)→
∫
d^4 k
(2π)^4
e(i /Dx)
(^2) /M 2
eik(x−y). (77.23)

77: Anomalies and the Path Integral for Fermions 462

Then we usef(∂)eikx=eikxf(∂+ik); eq. (77.23) becomes

δ^4 (x−y)→
∫ d (^4) k
(2π)^4
eik(x−y)e(i/D−/k)
(^2) /M 2
, (77.24)
where a derivative acting on the far right now yields zero. Wehave
(iD/−/k)^2 = /k^2 −i{k,/D/}−D/^2
=−k^2 −i{γμ,γν}kμDν−γμγνDμDν. (77.25)
Next we useγμγν=^12 ({γμ,γν}+ [γμ,γν]) =−gμν− 2 iSμνto get
(iD/−k/)^2 =−k^2 + 2ik·D+D^2 + 2iSμνDμDν. (77.26)
In the last term, we can use the antisymmetry ofSμνto replaceDμDνwith
1
2 [Dμ,Dν] =−
1
2 igFμν, which yields
(iD/−/k)^2 =−k^2 + 2ik·D+D^2 +gSμνFμν. (77.27)
We use eq. (77.27) in eq. (77.24), and then rescalekbyM; the result is
δ^4 (x−y)→M^4
∫ d (^4) k
(2π)^4
eiMk(x−y)e−k
2
e^2 ik·D/M+D
(^2) /M (^2) +gSμνFμν/M 2
.
(77.28)
Thus we have
Trδ^4 (x−x)γ 5 →M^4
∫
d^4 k
(2π)^4
e−k
2
Tre^2 ik·D/M+D
(^2) /M (^2) +gSμνFμν/M 2
γ 5.
(77.29)
We can now expand the exponential in inverse powers ofM; only terms up
toM−^4 will survive theM→ ∞limit. Furthermore, the trace over spin
indices will vanish unless there are four or more gamma matrices multiply-
ingγ 5. Together, these considerations imply that the only term that can
make a nonzero contribution is^12 (gSμνFμν)^2 /M^4. Thus we find
Trδ^4 (x−x)γ 5 →^12 g^2
∫ d (^4) k
(2π)^4
e−k
2
(TrFμνFρσ)(TrSμνSρσγ 5 ), (77.30)
where the first trace is over group indices (in the nonabeliancase), and the
second trace is over spin indices. The spin trace is
TrSμνSρσγ 5 = Tr ( 2 iγμγν)( 2 iγργσ)γ 5
=−^14 Trγμγνγργσγ 5
=iεμνρσ. (77.31)

77: Anomalies and the Path Integral for Fermions 463

To evaluate the integral overkin eq. (77.30), we analytically continue
to euclidean spacetime; this results in an overall factor ofi, as usual. Then
each of the four gaussian integrals gives a factor ofπ^1 /^2. So we find

Trδ^4 (x−x)γ 5 →−
g^2
32 π^2
εμνρσTrFμνFρσ. (77.32)
Using this in eq. (77.19), we get

(detJ)−^2 = exp
[
−
ig^2
16 π^2
∫
d^4 xα(x)εμνρσTrFμν(x)Fρσ(x)
]
. (77.33)

Including the transformation of the measure, eq. (77.18), in the transfor-
mation of the path integral, eq. (77.16), then yields

Z(A)→
∫
DΨDΨeiS(A)e−i
∫
d^4 x α(x)[(g^2 / 16 π^2 )εμνρσTrFμν(x)Fρσ(x)+∂μjμA(x)]
(77.34)
in place of eq. (77.16). This must be equal to the original expression for
Z(A), eq. (77.8). This implies that eq. (77.7) holds inside quantum correla-
tion functions, up to possible contact terms.
Note that this derivation of eq. (77.7) did not rely on an expansion in
powers ofg, and so eq. (77.7) is exact; there are no higher-order corrections.
This result is known as theAdler-Bardeen theorem. It can also be (and
originally was) established by a careful study of Feynman diagrams.
The Fujikawa method can be used to find the anomaly in the chiral
gauge theories that we studied in section 75, but the analysis is more in-
volved. Here we will quote only the final result.
Consider a left-handed Weyl field in a (possibly reducible) represen-
tation R of the gauge group. We define the chiral gauge currentjaμ ≡
ΨTRaγμPLΨ. Its covariant divergence (which should be zero, according to
Noether’s theorem) is given by

Dabμjbμ=
g^2
24 π^2
εμνρσ∂μTr
[
TRa(Aν∂ρAσ−^12 igAνAρAσ)
]
. (77.35)

Note that the right-hand side of eq. (77.35) isnot gauge invariant. The
anomaly spoils gauge invariance in chiral gauge theories, unless this right-
hand side happens to vanish for group-theoretic reasons. Weshow in prob-
lem 77.1 that this occurs if and only ifA(R) = 0, whereA(R) is the anomaly
coefficient of the representation R.
For comparison, note that eq. (77.7) can be written as

∂μjAμ=−
g^2
4 π^2
εμνρσ∂μTr
[
Aν∂ρAσ−^23 igAνAρAσ
]
. (77.36)

77: Anomalies and the Path Integral for Fermions 464

The relative value of the overall numerical prefactor in eqs. (77.35) and
(77.36) is easy to understand: there is a minus one-half in eq. (77.35) from
PL→−^12 γ 5 , and a one-third from regularizing to preserve symmetry among
the three external lines in the triangle diagram. (The relative coefficients
of the second terms have no comparably simple explanation.)
Finally, a related but more subtle problem, known as aglobal anomaly,
arises for theories with an odd number of Weyl fields in a pseudoreal rep-
resentation, such as the fundamental representation of SU(2). In this
case, every gauge field configurationAμ can be smoothly deformed into
another gauge field configurationA′μ that has the same action, but has
Z(A′) =−Z(A). Thus, when we integrate overA, the contribution from
A′cancels the contribution fromA, and the result is zero. Since its path
integral is trivial, this theory does not exist.

Problems
77.1) Show that the right-hand side of eq. (77.35) vanishes if and only if
A(R) = 0.

77.2) Show that the right-hand side of eq. (77.36) equals theright-hand side
of eq. (77.7).

78: Background Field Gauge 465

78 Background Field Gauge (73)
Prerequisite: 73
In the section, we will introduce a clever choice of gauge,background field
gauge, that greatly simplifies the calculation of the beta function for Yang–
Mills theory, especially at the one-loop level.
We begin with the lagrangian for Yang–Mills theory,
LYM=−^14 FaμνFμνa , (78.1)

where the field strength is

Fμνa =∂μAaν−∂νAaμ+gfabcAbμAcν. (78.2)
To evaluate the path integral, we must choose a gauge. As we saw in section
71, one large class of gauges corresponds to choosing a gauge-fixing function
Ga(x), and addingLgf+LghtoLYM, where

Lgf=−^12 ξ−^1 GaGa, (78.3)
Lgh= ̄ca
∂Ga
∂Abμ
Dbcμcc. (78.4)
HereDμbc=δbc∂μ−ig(TAa)bcAaμ=δbc∂μ+gfbacAaμis the covariant derivative
in the adjoint representation, andcand ̄care the ghost and antighost fields.
The notation∂Ga/∂Abμ means that any derivatives that act onAbμinGa
now act to the right in eq. (78.4).
We getRξ gauge by choosingGa =∂μAaμ. To getbackground field
gauge, we first introduce a fixed, classicalbackground fieldA ̄aμ(x), and the
corresponding background covariant derivative,

D ̄μ≡∂μ−igTAaA ̄aμ. (78.5)
Then we choose
Ga= (D ̄μ)ab(A−A ̄)bμ. (78.6)

The ghost lagrangian becomesLgh= ̄caD ̄μabDbcμcc, or, after an integration
by parts,
Lgh=−(D ̄μc ̄)a(Dμc)a, (78.7)

where (D ̄μ ̄c)a=D ̄μab ̄cband (Dμc)a=Dμaccc.
Under an infinitesimal gauge transformation, the change in the fields is
δGAaμ(x) =−Dacμθc(x), (78.8)

δGcb(x) =−igθa(x)(TAa)bccc(x), (78.9)
δGA ̄aμ(x) = 0. (78.10)
78: Background Field Gauge 466

The antighost ̄ctransforms in the same way asc(since the adjoint repre-
sentation is real). The background fieldA ̄is fixed, and so does not change
under a gauge transformation. Of course, this means thatLgfandLghare
notgauge invariant; their role is to fix the gauge.
We can, however, define abackground field gauge transformation, under
which only the background field transforms,

δBGA ̄aμ(x) =−D ̄acμθc(x), (78.11)
δBGAaμ(x) = 0, (78.12)
δBGcb(x) = 0. (78.13)
Obviously,LYM is invariant under this transformation (since it does not
involve the background field at all), butLgfandLghare not. However,
LgfandLghareinvariant under thecombined transformationδG+BG. For
Lgh, as given by eq. (78.7), this follows immediately from the fact that
DμandD ̄μhave the same transformation property under the combined
transformation, and that using covariant derivatives withall group indices
contracted always yields a gauge-invariant expression.
To use this argument onLgf, as given by eqs. (78.3) and (78.6), we need
to show that (A−A ̄)aμtransforms under the combined transformation in
the same way as does an ordinary field in the adjoint representation, such
as the ghost field in eq. (78.9). To show this, we write

δG+BG(A−A ̄)bμ=−(D−D ̄)baμθa
= +ig(A−A ̄)cμ(TAc)baθa
=−igθa(TAa)bc(A−A ̄)cμ. (78.14)
We used the complete antisymmetry of (TAc)ba=−ifcbato get the last line.
We see that (A−A ̄)aμtransforms like an ordinary field in the adjoint rep-
resentation, and so any expression that involves only covariant derivatives
(eitherD ̄μorDμ) acting on this field, with all group indices contracted, is
invariant under the combined transformation.
Therefore,the complete lagrangian,L=LYM+Lgf+Lgh, is invariant
under the combined transformation.
Now consider constructing the quantum action Γ(A,c, ̄c;A ̄). Recall from
section 21 that the quantum action can be expressed as the sumof all
1PI diagrams, with the external propagators replaced by thecorresponding
fields. In a gauge theory, the quantum action is in generalnot gauge
invariant, because we had to fix a gauge in order to carry out the path
integral. The quantum action thus depends on the choice of gauge, and

78: Background Field Gauge 467

hence (in the case of background field gauge) on the background fieldA ̄.
This is why we have writtenA ̄as an argument of Γ, but separated by a
semicolon to indicate its special role.
An important property of the quantum action is that it inherits all lin-
ear symmetries of the classical action; see problem 21.2. Inthe present
case, these symmetries include the combined gauge transformationδG+BG.
Therefore,the quantum action is also invariant under the combined trans-
formation. The quantum action takes its simplest form if we set the exter-
nal fieldAequal to the background fieldA ̄. Then, Γ(A,c, ̄ ̄c;A ̄) is invariant
under a gauge transformation of the form

δG+BGA ̄aμ(x) =−D ̄acμθc(x), (78.15)
δG+BGcb(x) =−igθa(x)(TAa)bccc(x). (78.16)
This is now simply an ordinary gauge transformation, withA ̄as the gauge
field.
The quantum action can be expressed as the classical action,plus loop
corrections. ForA=A ̄, we have

Γ(A,c, ̄ c ̄;A ̄) =
∫
d^4 x
[
−^14 F ̄aμνF ̄μνa −(D ̄μ ̄c)a(D ̄μc)a
]
+... , (78.17)
where the ellipses stand for the loop corrections. Note thatLgf has dis-
appeared [because we setA=A ̄in eq. (78.6)], andLghhas the form of a
kinetic term for a complex scalar field in the adjoint representation. This
term is therefore manifestly gauge invariant, as is theF ̄F ̄term.
The gauge invariance of the quantum action has an important conse-
quence for the loop corrections. In background field gauge, the renormal-
izingZfactors must respect the gauge invariance of the quantum action.
Therefore, using the notation of section 73, we must have

Z 1 =Z 2 , (78.18)
Z 1 ′ =Z 2 ′, (78.19)
Z 3 =Z 3 g=Z 4 g. (78.20)
Thus the relation between the bare and renormalized gauge couplings be-
comes
g^20 =Z 3 −^1 g^2 μ ̃ε. (78.21)

This relation now involves onlyZ 3. We can therefore compute the beta
function fromZ 3 alone. This is the major advantage of background field
gauge.

78: Background Field Gauge 468

To compute the loop corrections, we need to evaluate 1PI diagrams in
background-field gauge with the external propagators removed and replaced
with external fields; the external gauge field should be set equal to the
background field. The easiest way to do this is to set

A=A ̄+A (78.22)
at the beginning, and to write the path integral in terms ofA. Then theA
field appears only on internal lines, and theA ̄field only on external lines.
The gauge-fixing term now reads

Lgf=−^12 ξ−^1 (D ̄μAμ)a(D ̄νAν)a, (78.23)
and the ghost term is given by eq. (78.7).
The Feynman rules that follow fromLYM+Lgf+Lghare closely related
to those we found inRξgauge in section 72. The ghost and gluon prop-
agators are the same, and vertices involving allinternallines are also the
same. But if one or more gluon lines areexternal, then there are additional
contributions to the vertices fromLgf andLgh. We leave the details to
problem 78.1.
Further simplifications arise at the one-loop level. Using eq. (78.22) in
eq. (78.2), we find

Fμνa =∂μA ̄aν−∂νA ̄aμ+gfabcA ̄bμA ̄cν
+∂μAaν−∂νAaμ+gfabc(A ̄bμAcν+AbμA ̄cν) +gfabcAbμAcν
=F ̄μνa + (D ̄μAν)a−(D ̄νAμ)a+gfabcAbμAcν. (78.24)
We then have

LYM=−^14 F ̄aμνF ̄μνa −^12 (D ̄μAν)a(D ̄μAν)a+^12 (D ̄μAν)a(D ̄νAμ)a
−^12 gfabcF ̄aμνAbμAcν+... , (78.25)
where the ellipses stand for terms that are linear, cubic, orquartic inA.
Vertices arising from terms linear inAcannot appear in a 1PI diagram, and
the cubic and quartic vertices do not appear in the one-loop contribution
to theA ̄propagator.
The last term on the first line of eq. (78.25) can be usefully manipulated
with some dummy-index relabelings and integrations by parts; we have

(D ̄μAν)a(D ̄νAμ)a= (D ̄νAμ)c(D ̄μAν)c
=−Abμ(D ̄νD ̄μ)bcAcν
=−Abμ(D ̄μD ̄ν−[D ̄μ,D ̄ν])bcAcν
=−Abμ(D ̄μD ̄ν)bcAcν−ig(TAa)bcF ̄aμνAbμAcν
= +(D ̄μAμ)c(D ̄νAν)c−gfabcF ̄aμνAbμAcν. (78.26)
78: Background Field Gauge 469

Figure 78.1: The one-loop contributions to theA ̄propagator in background
field gauge; the dashed lines can be either ghosts or internalAgauge fields.
The dot denotes theF ̄AAvertex.

Now the first term on the right-hand side of eq. (78.26) has thesame form
as the gauge-fixing term. If we chooseξ= 1, these two terms will cancel.
Settingξ= 1, and including a renormalizing factor ofZ 3 , the terms of
interest in the complete lagrangian become

L=−^14 Z 3 F ̄aμνF ̄μνa −^12 Z 3 (D ̄μAν)a(D ̄μAν)a−(D ̄μc ̄)a(D ̄μc)a
−Z 3 gfabcF ̄aμνAbμAcν. (78.27)
In the ghost term, we have replacedDμwithD ̄μ; the vertex corresponding
to the droppedAterm does not appear in the one-loop contribution to
theA ̄propagator. Also, we can rescaleAto absorbZ 3 in all terms except
the first; sinceAnever appears on an external line, its normalization is
irrelevant, and always cancels among propagators and vertices. (The same
is true of the ghost field.)
The one-loop diagrams that contribute to theA ̄propagator are shown in
fig. (78.1). The dashed lines in the first two diagrams represent either theA
field or the ghost fields. In either case, the second diagram vanishes, because
it is proportional to

∫
d^4 ℓ/ℓ^2 , which is zero after dimensional regularization.
Note that the ghost term in eq. (78.27) has the form of a kinetic term
for a complex scalar field in the adjoint representation. In problem 73.1,
we found the contribution of a complex scalar field in a representation RCS
to Π(k^2 ) is

ΠCS(k^2 ) =−
g^2
24 π^2
T(RCS)
1
ε
+ finite. (78.28)
The ghost contribution is minus this, with RCS→A. (The minus sign is
from the closed ghost loop.) Thus we have

Πgh(k^2 ) = +
g^2
24 π^2
T(A)
1
ε
+ finite +O(g^4 ). (78.29)
For reference we recall that the counterterm contribution is

Πct(k^2 ) =−(Z 3 −1). (78.30)
78: Background Field Gauge 470

Next we consider the diagrams withAfields in the loop. If theF ̄AA
interaction term was absent, the calculation would again bea familiar one;
theD ̄AD ̄Aterm in eq. (78.27) has the form of a kinetic term for a real
scalar field that carries an extra indexν. That this index is a Lorentz
vector index is immaterial for the diagrammatic calculation; the index is
simply summed around the loop, yielding an extra factor ofd= 4. There
is also an extra factor of one-half (relative to the case of a complex scalar)
becauseAis real rather than complex. (Equivalently, the diagram hasa
symmetry factor ofS= 2 from exchange of the top and bottom internal
propagators when they do not carry charge arrows.) We thus have

ΠD ̄AD ̄A(k^2 ) =−
g^2
12 π^2
T(A)
1
ε
+ finite +O(g^4 ). (78.31)
If we now include theF ̄AAinteraction, we can think ofF ̄μνa as a constant
external field. We can then draw the third diagram of fig. (78.1), where and
each dot denotes a vertex factor of− 2 igfabcF ̄μνa. This vacuum diagram has
a symmetry factor ofS= 2×2: one factor of two for exchanging the top
and bottom propagators, and one for exchanging the left and right sources.
Its contribution to the quantum action is

iΓF ̄AA/V T=
1
4
(− 2 igfacdF ̄μνa)(− 2 igfbegF ̄ρσb)
( 1
i
) 2
μ ̃ε
∫ ddℓ
(2π)d
gμρδce
ℓ^2
gνσδdg
ℓ^2
=g^2 T(A)F ̄aμνF ̄μνa
(
i
8 π^2 ε
+ finite
)
, (78.32)
whereV Tis the volume of spacetime. Comparing this with the tree-level
lagrangian−^14 Z 3 F ̄F ̄, and recalling eq. (78.30), we see that eq. (78.32) is
equivalent to a contribution to Π(k^2 ) of

ΠF ̄AA(k^2 ) = +
g^2
2 π^2
T(A)
1
ε
+ finite. (78.33)
There is also a one-loop diagram with oneD ̄AD ̄Avertex and oneF ̄AA
vertex; however, contracting the vector indices on theAfields around the
loop leads to a factor ofF ̄μνgμν= 0. Similarly, a one-loop diagram with a
singleF ̄AAvertex vanishes.
We could also couple the gauge field to a Dirac fermion in the rep-
resentation RDF, and a complex scalar in the representation RCS. The
corresponding contributions to Π(k^2 ) were computed in section 73, and are
given by eq. (78.28) and

ΠDF(k^2 ) =−
g^2
6 π^2
T(RDF)
1
ε
+ finite, (78.34)
78: Background Field Gauge 471

Adding up eqs. (78.28), (78.29), (78.30), (78.31), (78.33), and (78.34), we
find that finiteness of Π(k^2 ) requires

Z 3 = 1+
g^2
24 π^2
[(
+1−2+12
)
T(A)− 4 T(RDF)−T(RCS)
] 1
ε
+O(g^4 ) (78.35)
in theMS renormalization scheme.
The analysis of section 28 now results in a beta function of

β(g) =−
g^3
48 π^2
[
11 T(A)− 4 T(RDF)−T(RCS)
]
+O(g^5 ). (78.36)
A Majorana fermion or a Weyl fermion makes half the contribution of a
Dirac fermion in the same representation; a real scalar fieldmakes half the
contribution of a complex scalar field. (Majorana fermions and real scalars
must be in real representations of the gauge group.)
In quantum chromodynamics, the gauge group is SU(3), and there are
nF= 6 flavors of quarks (which are Dirac fermions) in the fundamental
representation. We therefore haveT(A) = 3,T(RDF) =^12 nF, andT(RCS) =
0; therefore

β(g) =−
g^3
16 π^2
(
11 −^23 nF
)
+O(g^5 ). (78.37)
We see that the beta function is negative fornF ≤16, and so QCD is
asymptotically free.

Problems
78.1) Compute the tree-level vertex factors in background field gauge for all
vertices that connect one or more external gluons with two ormore
internal lines (ghost or gluon).

78.2) Our one-loop corrections can be interpreted as functional determi-
nants. Define
R,(a,b)≡D ̄

(^2) +gTa
RF ̄
a
μνS
μν
(a,b), (78.38)
whereD ̄μ=∂μ−ig(TRa)A ̄aμis the background-covariant derivative in
the representation R, implicitly multiplied by the indentity matrix
for the (a,b) representation of the Lorentz group, andS(μνa,b)are the
Lorentz generators for that representation; in particular,
S(1μν,1)= 0, (78.39)
S(2μν,1)⊕(1,2)=i 4 [γμ,γν], (78.40)
(Sμν(2,2))αβ=−i(δμαδνβ−δναδμβ). (78.41)

78: Background Field Gauge 472

Show that the one-loop contribution to the terms in the quantum
action that do not depend on the ghost fields is given by
expiΓ 1 −loop(A, ̄ 0 ,0;A ̄)∝(det A,(1,1))+1
×(det A,(2,2))−^1 /^2
×(det RDF,(2,1)⊕(1,2))+1/^2
×(det RCS,(1,1))−^1. (78.42)
Verify that this expression agrees with the diagrammatic analysis in
this section.
79: Gervais–Neveu Gauge 473

79 Gervais–Neveu Gauge (78)
Prerequisite: 78
In section 78, we used background field gauge to set up the computation
of a quantum action that is gauge invariant. Given this quantum action,
we can use it to compute scattering amplitudes via the corresponding tree
diagrams, as discussed in section 19. Since the ghost fields in the quantum
action do not contribute to tree diagrams, we can simply dropall the ghost
terms in the quantum action.
Because the quantum action computed in background field gauge is
itself gauge invariant, it requires further gauge fixing to specify the gluon
propagator and vertices. We can choose whatever gauge is most convenient;
for example,Rξgauge. In principle, this gauge fixing involves introducing
newghost fields, but, once again, these do not contribute to treediagrams,
and so we can ignore them.
If we start with the tree-level approximation to the quantumaction,
then, inRξgauge, we simply get the gluon propagator and vertices of
section 72. As we noted there, the complexity of the three- and four-gluon
vertices inRξgauge leads to long, involved computations of even simple
processes like gluon-gluon scattering.
In this section, we will introduce another gauge,Gervais–Neveu gauge,
that simplifies these tree-level computations.
We begin by specializing to the gauge group SU(N), and working with
the matrix-valued fieldAμ=AaμTa. For later convenience, we will normal-
ize the generators via
TrTaTb=δab. (79.1)

With this choice, their commutation relations become

[Ta,Tb] =i
√
2 fabcTc. (79.2)
The tree-level action is specified by the Yang–Mills lagrangian,

LYM=−^14 TrFμνFμν, (79.3)
where the matrix-valued field strength is

Fμν=∂μAν−∂νAμ−√ig 2 [Aμ,Aν]. (79.4)
Let us introduce the matrix-valued complex tensor
Hμν≡∂μAν−√ig 2 AμAν. (79.5)
ThenFμνis the antisymmetric part ofHμν,

Fμν=Hμν−Hνμ. (79.6)
79: Gervais–Neveu Gauge 474

The Yang–Mills lagrangian can now be written as

LYM=−^12 Tr
(
HμνHμν−HμνHνμ
)
. (79.7)

To fix the gauge, we choose a matrix-valued gauge-fixing functionG(x),
and add
Lgf=−^12 TrGG (79.8)

toLYM. Here we have set the gauge parameterξto one, and ignored the
ghost lagrangian (since, as we have already discussed, it does not affect tree
diagrams). The choice ofGthat yields Gervais–Neveu gauge is

G=Hμμ. (79.9)
At first glance, this choice seems untenable, because we see from eq. (79.5)
that thisG(and henceLgf) is not hermitian. However, because the role of
Lgfis merely to fix the gauge, it is acceptable forLgfto be nonhermitian.
Combining eqs. (79.7) and (79.8), we get a total, gauge-fixedlagrangian

L=−^12 Tr
(
HμνHμν−HμνHνμ+HμμHνν
)
. (79.10)

Consider the terms inLwith two derivatives. After some integrations by
parts, those from the third term in eq. (79.10) cancel those from the second,
leading to
L 2 ∂=−^12 Tr∂μAν∂μAν, (79.11)

just as inRξgauge withξ= 1. Now consider the terms with no derivatives.
Once again, those from the third term in eq. (79.10) cancel those from the
second (after using the cyclic property of the trace), leading to

L 0 ∂= +^14 g^2 TrAμAνAμAν. (79.12)
Finally, we have the terms with one derivative,

L 1 ∂= +√ig 2 Tr
(
∂μAνAμAν−∂μAνAνAμ+∂μAμAνAν
)
. (79.13)

Each derivative acts only on the field to its immediate right.If we integrate
by parts in the last term in eq. (79.13), we generate two terms; one of these
cancels the first term in eq. (79.13), and the other duplicates the second.
Thus we have
L 1 ∂=−i

√
2 gTr∂μAνAνAμ. (79.14)
Combining eqs. (79.11), (79.12), and (79.14), we find

L= Tr
(
−^12 ∂μAν∂μAν−i
√
2 g ∂μAνAνAμ+^14 g^2 AμAνAμAν
)
. (79.15)

79: Gervais–Neveu Gauge 475

Because this lagrangian has a rather simple structure in terms of the matrix-
valued fieldAμ, it is helpful to stick with this notation, rather than trying
to reexpressLin terms ofAaμ= Tr(TaAμ). In the next section, we explore
the Feynman rules for a matrix-valued field in a simplified context.

Reference Notes
Gervais–Neveu gauge and some interesting variations are discussed inSiegel.

80: The Feynman Rules forN×NMatrix Fields 476

80 The Feynman Rules forN×N Matrix Fields (10)
Fields
Prerequisite: 10
In section 79, we found that the lagrangian for SU(N) Yang–Mills theory
in Gervais–Neveu gauge is

L= Tr
(
−^12 ∂μAν∂μAν−i
√
2 g ∂μAνAνAμ+^14 g^2 AμAνAμAν
)
, (80.1)
whereAμ(x) is a traceless hermitianN×Nmatrix. In this section, we will
work out the Feynman rules for a simplified model of a scalar field that
keeps the essence of the matrix structure.
LetB(x) be a hermitianN×Nmatrix that isnottraceless. LetTabe
a complete set ofN^2 hermitianN×Nmatrices normalized according to

TrTaTb=δab. (80.2)
We will take one of these matrices,TN
2
, to be proportional to the identity
matrix; then eq. (80.2) requires the rest of theTa’s to be traceless. We can
expandB(x) in theTa’s, with coefficient fieldsBa(x),

B(x) =Ba(x)Ta, (80.3)
Ba(x) = TrTaB(x), (80.4)
where the repeated index in eq. (80.3) is implicitly summed overa= 1 to
N^2.
Consider a lagrangian forB(x) of the form

L= Tr
(
−^12 ∂μB∂μB+^13 gB^3 −^14 λB^4
)
. (80.5)

Using eqs. (80.2) and (80.3), we find an expression forLin terms of the
coefficient fields,

L=−^12 ∂μBa∂μBa+^13 gTr(TaTbTc)BaBbBc
−^14 λTr(TaTbTcTd)BaBbBcBd. (80.6)
It is easy to read off the Feynman rules from this form ofL. The propagator
for the coefficient fieldBais

∆ ̃ab(k^2 ) = δ
ab
k^2 −iǫ
. (80.7)
There is a three-point vertex with vertex factor 2igTr(TaTbTc), and a four-
point vertex with vertex factor− 6 iλTr(TaTbTcTd). This clearly leads to
messy and complicated formulae for scattering amplitudes.

80: The Feynman Rules forN×NMatrix Fields 477

k
i l
j
Figure 80.1: The double-line notation for the propagator ofa hermitian
matrix field.

Figure 80.2: 3- and 4-point vertices in the double-line notation.
Instead, let us work withLin the form of eq. (80.5). Writing the matrix
indices explicitly, with one up and one down (and employing the rule that
two indices can be contracted only if one is up and one is down), we have
B(x)ij=Ba(x)(Ta)ij. This implies that the propagator forBijis

∆ ̃ijkl(k^2 ) =(T
a)ij(Ta)kl
k^2 −iǫ
. (80.8)
Since theTamatrices form a complete set, there is a completeness relation
of the form (Ta)ij(Ta)kl∝δilδkj. To get the constant of proportionality, set
j=kandl=ito turn the left-hand side into (Ta)ik(Ta)ki= Tr(TaTa), and
the right-hand side intoδiiδkk=N^2. From eq. (80.2) we have Tr(TaTa) =
δaa=N^2. So the constant of proportionality is one, and

(Ta)ij(Ta)kl=δilδkj. (80.9)
We can represent the B propagator with a double-line notation, as
shown in fig. (80.1). The arrow on each line points from an up index to
a down index. Since the interactions are simple matrix products, with an
up index from one field contracted with a down index from an adjacent
field, the vertices follow the pattern shown in fig. (80.2). Since ann-point
vertex of this type has only ann-fold cyclic symmetry (rather than ann!-
fold permutation symmetry), the vertex factor isitimes the coefficient of
Tr(Bn) inLtimesn(rather thann!). Thus, for the lagrangian of eq. (80.5),
the 3- and 4-point vertex factors areigand−iλ.
Now consider a scattering process. Particles corresponding to the coef-
ficient fields labeled by the indicesa 1 anda 2 (and with four-momentak 1

80: The Feynman Rules forN×NMatrix Fields 478

4
1
2 3
4
(^11)
2
2
3
3
4
Figure 80.3: Tree diagrams with four external lines. Five more diagrams
of each of these three types, with the external labels 2, 3, and 4 permuted,
also contribute.
andk 2 ) scatter into particles corresponding to the coefficient fields labeled
by the indicesa 3 anda 4 (and with four-momentak 3 andk 4 ). We wish to
compute the scattering amplitude for this process, at tree level.
There are 18 contributing Feynman diagrams. Three are shownin
fig. (80.3); the remaining 15 are obtained by makingnoncylicpermutations
of the labels 1, 2 , 3 ,4 (equivalent to making unrestricted permutations of
2 , 3 ,4). For simplicity, we will treat all external momenta as outgoing;
thenk^01 andk^02 are negative, andk 1 +k 2 +k 3 +k 4 = 0. Each external
line carries a factor ofTai, with its matrix indices contracted by following
the arrows backward through the diagrams. Omitting theiǫ’s in the prop-
agators (which are not relevant for tree diagrams), the resulting tree-level
amplitude is
iT = Tr(Ta^1 Ta^2 Ta^3 Ta^4 )
(
(ig)^2 (−i)
(k 1 +k 2 )^2

+
(ig)^2 (−i)
(k 1 +k 4 )^2
−iλ
)
+
(
(234)→(342),(423),(243),(432),(324)
)
. (80.10)

More generally, we can see that the value of any tree-level diagram with
nexternal lines is proportional to Tr(Tai^1 ...Tain). If the diagram is drawn
in planar fashion (that is, with no crossed lines), then the ordering of the
aiindices in the trace is determined by the cyclic ordering of the labels
on the external lines (which we take to be couterclockwise). Then, each
internal line contributes a factor of−i/k^2 , each 3-point vertex a factor of
ig, and each four-point vertex a factor of−iλ. These are thecolor-ordered
Feynman rules for this theory.
Return now toiT as given by eq. (80.10). Suppose that we wish to
square this amplitude, and sum over all possible particle types for each
incoming or outgoing particle. We then have to evaluate expressions like

Tr(Ta^1 Ta^2 Ta^3 Ta^4 )[Tr(Ta^1 Ta^2 Ta^4 Ta^3 )]∗, (80.11)
80: The Feynman Rules forN×NMatrix Fields 479

3
4
1
2
3
4
1
2
Figure 80.4: Evaluation of Tr(Ta^1 Ta^2 Ta^3 Ta^4 )[Tr(Ta^1 Ta^2 Ta^4 Ta^3 )]∗, with all
repeated indices summed. Each of the two closed single-lineloops yields a
factor ofδii=N.

with all repeated indices summed. Using the hermiticity of theTamatrices,
we have
[Tr(Ta^1 ...Tan)]∗= Tr(Tan...Ta^1 ), (80.12)

It is then easiest to evaluate eq. (80.11) diagrammatically, as shown in
fig. (80.4). Each closed single-line loop yields a factor ofδii=N. The
result is that the absolute square of any particular trace yields a factor of
N^4 , and the product of any trace times the complex conjugate of any other
different trace yields a factor ofN^2.
The coefficient of both Tr(Ta^1 Ta^2 Ta^3 Ta^4 ) and Tr(Ta^1 Ta^4 Ta^3 Ta^2 ) in
eq. (80.10) is

A 3 ≡
g^2
(k 1 +k 2 )^2
+
g^2
(k 1 +k 4 )^2
−λ. (80.13)
Similarly, the coefficient of both Tr(Ta^1 Ta^3 Ta^4 Ta^2 ) and Tr(Ta^1 Ta^2 Ta^4 Ta^3 )
is

A 4 ≡
g^2
(k 1 +k 3 )^2
+
g^2
(k 1 +k 2 )^2
−λ , (80.14)
and of both Tr(Ta^1 Ta^4 Ta^2 Ta^3 ) and Tr(Ta^1 Ta^3 Ta^2 Ta^4 ) is

A 2 ≡
g^2
(k 1 +k 4 )^2
+
g^2
(k 1 +k 3 )^2
−λ. (80.15)
Thus we have
∑
a 1 ,a 2 ,a 3 ,a 4

|T|^2 = (2N^4 + 2N^2 )
∑
j
|Aj|^2 + 4N^2
∑
j 6 =k
A∗jAk
= (2N^4 − 2 N^2 )
∑
j
|Aj|^2 + 4N^2 (
∑
j
A∗j)(
∑
k
Ak), (80.16)
wherejandkare summed over 2, 3 ,4.

80: The Feynman Rules forN×NMatrix Fields 480

i l
j k
i l
k
1
N j
Figure 80.5: The propagator for a traceless hermitian field.
Now suppose we wish to impose the condition that the matrix fieldB
istraceless: TrB= 0. This means that we eliminate the component field
witha=N^2 , corresponding to the matrixTN
2
=N−^1 /^2 I. We must also
eliminateTN
2
from the sum in eq. (80.9), leading to

(Ta)ij(Ta)kl=δilδkj−N^1 δijδkl. (80.17)
This can all be done diagrammatically by replacing the propagator in
fig. (80.1) with the one in fig. (80.5). (The kinematic factor,−i/k^2 , is un-
changed.) Fig. (80.5) must now be used as the internal propagator in the
diagrams of fig. (80.3). Also, when we multiply one diagram bythe complex
conjugate of another in the computation of

∑
a 1 ...an|T|^2 , we must use the
propagator of fig. (80.5) to connect the external line of one diagram with
the matching external line of the complex conjugate diagram. Although
these computations are still straightforward, they can become considerably
more involved.

Problems
80.1) Show that the color-ordered Feynman rules, and the rules for compo-
nent fields given after eq. (80.6), agree in the caseN= 1.

80.2) Verify the results quoted after eq. (80.12).

80.3) Compute

∑
a 1 ,a 2 ,a 3 ,a 4 |Tr(Ta^1 Ta^2 Ta^3 Ta^4 )|^2 for the case of traceless
Ta’s.
80.4)The large-N limit.Letλ=cg^2 , wherecis a number of order one. Now
consider evaluating the path integral, without sources, asa function
ofgandN,

Z(g,N) =eiW(g,N)=
∫
DB ei
∫
ddxL, (80.18)
whereW(g,N) is normalized byW(0,N) = 0. As usual,W can be
expressed as a sum of connected vacuum diagrams, which we draw
in the double-line notation. Consider a diagram withV 3 three-point
vertices,V 4 four-point vertices,Epropagators oredges, andFclosed
single-line loops orfaces.
80: The Feynman Rules forN×NMatrix Fields 481

a) Find the dependence ongandN of a diagram specified by the
values ofV 3 ,V 4 ,E, andF.
b) ExpressEfor a vacuum diagram in terms ofV 3 andV 4.
c) Recall, derive, or look up the formula for theEuler characterχof
the two-dimensional surface of a polyhedron in terms of the values of
V ≡V 3 +V 4 ,E, andF. The Euler character is related to thegenus
Gof the surface byχ= 2− 2 G;Gcounts the number of handles, so
that a sphere has genus zero, a torus has genus one, etc.
d) Consider the limitg→0 andN→ ∞with the’t Hooft coupling
λ ̄=g^2 Nheld fixed (and not necessarily small). Show thatW( ̄λ,N)
has atopological expansionof the form
W( ̄λ,N) =
∑∞
G=0
N^2 −^2 GWG(λ ̄), (80.19)
whereWG( ̄λ) is given by a sum over diagrams that form polyhedra
with genusG. In particular, the leading term,W 0 ( ̄λ), is given by
a sum over diagrams with spherical topology, also known asplanar
diagrams.
81: Scattering in Quantum Chromodynamics 482

81 Scattering in Quantum Chromodynamics (60, 79, 80)
Prerequisite: 60, 79, 80
In section 79, we found that the lagrangian for SU(N) Yang–Mills theory
in Gervais–Neveu gauge is

L= Tr
(
−^12 ∂μAν∂μAν−i
√
2 g ∂μAνAνAμ+^14 g^2 AμAνAμAν
)
, (81.1)
whereAμ(x) is a traceless hermitianN×Nmatrix. For quantum chromo-
dynamics,N= 3, but we will leaveNunspecified in our calculations. In
section 80, we worked out thecolor-ordered Feynman rulesfor a scalar ma-
trix field; the same technology applies here as well. In particular, we draw
each tree diagram in planar fashion (that is, with no crossedlines). Then
the cyclic, counterclockwise orderingi 1 ...inof the external lines fixes the
color factor as Tr(Tai^1 ...Tain), where the generator matrices are normal-
ized via Tr(TaTb) =δab. The tree-leveln-gluon scattering amplitude is
then written as

T=gn−^2
∑
noncyclic
perms
Tr(Ta^1 ...Tan)A(1,...,n), (81.2)
where we have pulled out the coupling constant dependence, andA(1,...,n)
is apartial amplitude that we compute with the color-ordered Feynman
rules. The partial amplitudes are cyclically symmetric,

A(2,...,n,1) =A(1, 2 ,...,n). (81.3)
The sum in eq. (81.2) is over allnoncyclicpermutations of 1...n, which is
equivalent to a sum overallpermutations of 2...n.
From the first term in eq. (81.1), we see that the gluon propagator is
simply
∆ ̃μν(k) = gμν
k^2 −iǫ

. (81.4)
Here we have left out the matrix indices since we have alreadyaccounted
for them with the color factor in eq. (81.2). The second and third terms
in eq. (81.1) yield three- and four-gluon vertices. The three-gluon vertex
factor (again without the matrix indices) is

iVμνρ(p,q,r) =i(−i
√
2 g)(−ipρgμν)
+ [ 2 cyclic permutations of (μ,p),(ν,q),(ρ,r) ]
=−i
√
2 g(pρgμν+qμgνρ+rνgρμ), (81.5)
81: Scattering in Quantum Chromodynamics 483

where the four-momentap,q, andr are all taken to be outgoing. The
four-gluon vertex factor is simply

iVμνρσ=ig^2 gμρgνσ. (81.6)
However, in the context of the color-ordered rules, it is simpler to designate
the outgoing four-momentum on each external line aski, and contract the
vector index with the corresponding polarization vectorεi. (For now we
suppress the helicity labelλ =±.) In this notation, the vertex factors
become

iV 123 =−i
√
2 g
[
(ε 1 ε 2 )(k 1 ε 3 ) + (ε 2 ε 3 )(k 2 ε 1 ) + (ε 3 ε 1 )(k 3 ε 2 )
]
, (81.7)
iV 1234 = +ig^2 (ε 1 ε 3 )(ε 2 ε 4 ), (81.8)
where the external lines are numbered sequentially, counterclockwise around
the vertex. (Of course, if an attached line is internal, the corresponding
polarization vector is simply a placeholder for an internalpropagator.)
The color-ordered three-point vertex, eq. (81.7), is antisymmetric on the
reversal 123↔321, while the four-point vertex, eq. (81.8), is symmetric on
the reversal 1234↔4321. This implies thereflection identity,

A(n,..., 2 ,1) = (−1)nA(1, 2 ,...,n), (81.9)
which will be useful later.
It is clear from eqs. (81.7) and (81.8) that every term in any tree-level
scattering amplitude is proportional to products of polarization vectors
with each other, or with external momenta. (Actually, this follows directly
from Lorentz invariance, and the fact that the scattering amplitude is linear
in each polarization.) We get one momentum factor from each three-point
vertex. Since every tree diagram withnexternal lines has no more than
n−2 vertices, there are no more thann−2 momenta to contract with the
npolarizations. Therefore, every term in every tree-level amplitude must
include at least one product of two polarization vectors. Then, if the prod-
uct of every possible pair of polarization vectors vanishes, the tree-level
amplitude for that process is zero.
We will now show that this is indeed the case if all, or all but one, of
the external gluons have the same helicity. (Here we are using the seman-
tic convention of section 60: the helicity of an external gluon is specified
relative to the outgoing four-momentumkithat labels the corresponding
external line. If that gluon is actually incoming—as indicated by a negative
value ofki^0 —then its physical helicity is opposite to its labeled helicity.)

81: Scattering in Quantum Chromodynamics 484

To proceed, we recall from section 60 some formulae for products of
polarization vectors in the spinor-helicity formalism,

ε+(k;q)·ε+(k′;q′) =
〈q q′〉[k k′]
〈q k〉〈q′k′〉
, (81.10)
ε−(k;q)·ε−(k′;q′) =
[q q′]〈k k′〉
[q k] [q′k′]
, (81.11)
ε+(k;q)·ε−(k′;q′) =
〈q k′〉[k q′]
〈q k〉[q′k′]
. (81.12)
The first argument of eachεis the momentum of the corresponding line;
the second argument is an arbitrary reference momentum. Recall that the
twistor producs〈q k〉and [q k] are antisymmetric, and hence〈q q〉= [q q] =

Using this fact in eq. (81.10), we see that choosing the same reference
momentumqfor all positive-helicity polarizations results in a vanishing
product for any pair of them. Furthermore, if we choose thisqequal to
the momentumk′of a negative-helicity gluon, eq. (81.12) tells us that the
product of its polarization with that of any positive-helicity gluon also
vanishes. Thus, if all, or all but one, of the external gluonshave positive
helicity, all possible polarization products are zero, andhence the tree-level
scattering amplitude is also zero. Thus we have shown that
A(1±, 2 +,...,n+) = 0, (81.13)
where the superscripts are the helicities. Of course, the same is true if all,
or all but one, of the helicities are negative,

A(1±, 2 −,...,n−) = 0. (81.14)
Now we turn to the calculation of some nonzero tree-level partial am-
plitudes, beginning withA(1−, 2 −, 3 +, 4 +). The contributing color-ordered
Feynman diagrams are shown in fig. (81.1). We choose the reference mo-
menta to beq 1 =q 2 =k 3 andq 3 =q 4 =k 2. Then all polarization products
vanish, with the exception of

ε 1 ·ε 4 =ε−(k 1 ,q 1 )·ε+(k 4 ,q 4 )
=ε−(k 1 ,k 3 )·ε+(k 4 ,k 2 )
=
〈2 1〉[4 3]
〈2 4〉[3 1]
. (81.15)
With this choice of the reference momenta, the third diagramin fig. (81.1)
obviously vanishes, because it has a factor ofε 1 ·ε 3 = 0 (and also, for good

81: Scattering in Quantum Chromodynamics 485

5
1
2 3
(^14)
(^22)
1
(^33)
(^44)
5
Figure 81.1: Diagrams for the partial amplitudeA(1, 2 , 3 ,4).
measure,ε 2 ·ε 4 = 0). Now consider the 235 vertex in the second diagram;
we have
V 235 ∝(ε 2 ε 3 )(k 2 ε 5 ) + (ε 3 ε 5 )(k 3 ε 2 ) + (ε 5 ε 2 )(k 5 ε 3 ), (81.16)
whereε 5 is a placeholder for an internal propagator. The first term in
eq. (81.16) vanishes becauseε 2 ·ε 3 = 0. The second term vanishes because
k 3 =q 2 andq 2 ·ε 2 = 0. Finally, the third term vanishes becausek 5 =
−k 2 −k 3 =−q 3 −k 3 , andq 3 ·ε 3 =k 3 ·ε 3 = 0. Hence the 235 vertex vanishes,
and therefore so does the second diagram.
That leaves only the first diagram. We then have
ig^2 A(1−, 2 −, 3 +, 4 +) = (iV 125 )(iV 345 ′)
∣∣
∣εμ
5 εν 5 →igμν/s^12

, (81.17)
where 5′means the momentum is−k 5 rather thank 5 , and

s 12 ≡−(k 1 +k 2 )^2 =〈1 2〉[2 1]. (81.18)
We have

iV 125 =−i
√
2 g
[
(ε 1 ε 2 )(k 1 ε 5 ) + (ε 2 ε 5 )(k 2 ε 1 ) + (ε 5 ε 1 )(k 5 ε 2 )
]
, (81.19)
but the first term vanishes becauseε 1 ·ε 2 = 0. Similarly, the first term of

iV 345 ′=−i
√
2 g
[
(ε 3 ε 4 )(k 3 ε 5 ) + (ε 4 ε 5 )(k 4 ε 3 ) + (ε 5 ε 3 )(−k 5 ε 4 )
]
(81.20)
also vanishes. When we take the product of these two vertices, and replace
the internal polarizations with the propagator, as indicated in eq. (81.17),
only the product of the third term of eq. (81.19) with the second term
of eq. (81.20) is nonzero; all other terms include a vanishing product of
polarizations. We get

ig^2 A(1−, 2 −, 3 +, 4 +) = (−i
√
2 g)^2 (i/s 12 )(ε 1 ε 4 )(k 5 ε 2 )(k 4 ε 3 ). (81.21)
81: Scattering in Quantum Chromodynamics 486

Sincek 5 =−k 1 −k 2 , andk 2 ·ε 2 = 0, we havek 5 ·ε 2 =−k 1 ·ε 2. We evaluate
k 1 ·ε 2 andk 4 ·ε 3 via the general formulae

p·ε+(k;q) =
〈q p〉[pk]
√
2 〈q k〉
, (81.22)
p·ε−(k;q) =
[q p]〈pk〉
√
2 [q k]
. (81.23)
Settingq 2 =k 3 andq 3 =k 2 , we get

k 1 ·ε 2 =
[3 1]〈1 2〉
√
2 [3 2]
, (81.24)
k 4 ·ε 3 =
〈√2 4〉[4 3]
2 〈2 3〉
. (81.25)
Using eqs. (81.15), (81.18), (81.24), and (81.25) in eq. (81.21), and using
antisymmetry of the twistor products to cancel common factors, we get

A(1−, 2 −, 3 +, 4 +) =
〈2 1〉[4 3]^2
[2 1] [3 2]〈2 3〉
. (81.26)
We can make our result look nicer by multiplying the numerator and
denominator by〈3 4〉. In the numerator, we use

〈3 4〉[4 3] =s 34 =s 12 =〈1 2〉[2 1], (81.27)
and cancel the [2 1] with the one in the denominator. Now multiply the nu-
merator and denominator by〈4 1〉, and use the momentum-conservation
identity (see problem 60.2) to replace 〈4 1〉[4 3] in the numerator with
−〈2 1〉[2 3], and cancel the [2 3] with the [3 2] in the denominator (which
yields a minus sign). Finally, multiply the numerator and denominator by
〈1 2〉to get

A(1−, 2 −, 3 +, 4 +) =
〈1 2〉^4
〈1 2〉〈2 3〉〈3 4〉〈4 1〉
. (81.28)
This is our final result forA(1−, 2 −, 3 +, 4 +).
Now, using cyclic symmetry, we can get any partial amplitudewhere
the two negative helicities are adjacent; for example,

A(1+, 2 −, 3 −, 4 +) =
〈2 3〉^4
〈1 2〉〈2 3〉〈3 4〉〈4 1〉
. (81.29)
We must still calculate one partial amplitude where the negative helicities
are not adjacent, such asA(1−, 2 +, 3 −, 4 +). Once we have it, we can use
cyclic symmetry to get all the remaining partial amplitudes.

81: Scattering in Quantum Chromodynamics 487

Before turning to this calculation, let us consider the problem of squar-
ing the total amplitude and summing over colors. Because thegenerator
matrices are traceless, we should (as we discussed in section 80) use the
completeness relation

(Ta)ij(Ta)kl=δilδkj−N^1 δijδkl. (81.30)
However, recall that the Yang–Mills field strength is

Fμν=∂μAν−∂νAμ−√ig 2 [Aμ,Aν]. (81.31)
If we allow a generator matrix proportional to the identity,which corre-
sponds to a gauge group of U(N) rather than SU(N), then this extra U(1)
generator commutes with every other generator. Thus the U(1) field does
not appear in the commutator term in eq. (81.31). Since it is this commuta-
tor term that is responsible for the interaction of the gluons, the U(1) field
is a free field. Therefore, any scattering amplitude involving the associated
particle (which we will call thefictitious photon) must be zero. Thus, if we
write a scattering amplitude in the form of eq. (81.2), and replace one of
theTa’s with the identity matrix, the result must be zero.
Thisdecoupling of the fictitious photonallows us to use the much simpler
completeness relation
(Ta)ij(Ta)kl=δilδkj (81.32)

in place of eq. (81.30). There is no need to subtract the U(1) generator
from the sum over the generators, as we did in eq. (81.30), because the
terms involving it vanish anyway.
The decoupling of the fictitious photon is useful in another way. Let us
apply it to the case ofn= 4, and setTa^4 ∝Iin eq. (81.2). Then we have

0 = Tr(Ta^1 Ta^2 Ta^3 )
[
A(1, 2 , 3 ,4) +A(1, 2 , 4 ,3) +A(1, 4 , 2 ,3)
]
+ Tr(Ta^1 Ta^3 Ta^2 )
[
A(1, 3 , 2 ,4) +A(1, 3 , 4 ,2) +A(1, 4 , 3 ,2)
]
. (81.33)

The contents of each square bracket must vanish. Requiring this of the first
term yields

A(1, 2 , 3 ,4) =−A(1, 2 , 4 ,3)−A(1, 4 , 2 ,3). (81.34)
Assigning some helicities, this reads

A(1−, 2 +, 3 −, 4 +) =−A(1−, 2 +, 4 +, 3 −)−A(1−, 4 +, 2 +, 3 −). (81.35)
Note that we have now expressed a partial amplitude with nonadjacent
negative helicities in terms of partial amplitudes with adjacent negative

81: Scattering in Quantum Chromodynamics 488

helicities, which we have already calculated. Thus we have

A(1−, 2 +, 3 −, 4 +) =−
[
〈3 1〉^4
〈3 1〉〈1 2〉〈2 4〉〈4 3〉
+
〈3 1〉^4
〈3 1〉〈1 4〉〈4 2〉〈2 3〉
]
= −
〈1 3〉^3
〈2 4〉
[ 1
〈1 2〉〈3 4〉
+
1
〈1 4〉〈2 3〉
]
= −
〈1 3〉^3
〈2 4〉
[
〈1 4〉〈2 3〉+〈1 2〉〈3 4〉
〈1 2〉〈3 4〉〈1 4〉〈2 3〉
]
= −
〈1 3〉^3
〈2 4〉
[
−〈1 3〉〈4 2〉
〈1 2〉〈3 4〉〈1 4〉〈2 3〉
]
, (81.36)
where the last line follows from the Schouten identity (see problem 50.3).
A final clean-up yields

A(1−, 2 +, 3 −, 4 +) =
〈1 3〉^4
〈1 2〉〈2 3〉〈3 4〉〈4 1〉
. (81.37)
Now that we have all the partial amplitudes, we can compute the color-
summed|T|^2. There are only three partial amplitudes that are not related
by either cyclic permutations, eq. (81.3), or reflections, eq. (81.9); we can
take these to be

A 3 ≡A(1, 2 , 3 ,4), (81.38)
A 4 ≡A(1, 3 , 4 ,2), (81.39)
A 2 ≡A(1, 4 , 2 ,3), (81.40)
where the subscript on the left-hand side is the third argument on the
right-hand side. (Switching the second and fourth arguments is equivalent
to a reflection and a cyclic permutation, and so leaves the partial amplitude
unchanged.) This mimics the notation we used at the end of section 80,
and we can apply our result from there to the color sum,
∑

colors
|T|^2 = 2N^2 (N^2 −1)g^4
∑
j
|Aj|^2 + 4N^2 g^4 (
∑
j
A∗j)(
∑
k
Ak), (81.41)
wherej andk are summed over 2, 3 ,4. In the present case, however,
eq. (81.34) is equivalent to

∑
jAj = 0, so the second term in eq. (81.41)
vanishes. Our result for the color-summed squared amplitude is then

∑
colors
|T|^2 = 2N^2 (N^2 −1)g^4
(
|A 2 |^2 +|A 3 |^2 +|A 4 |^2
)
. (81.42)

81: Scattering in Quantum Chromodynamics 489

4 1
2 3
4
5
1
2
5
3
Figure 81.2: Color-ordered diagrams for ̄qqggscattering.
3
1
2
1
2 3
4
4
Figure 81.3: The double-line version of fig. (81.2); the associated color factor
is (Ta^3 Ta^4 )i 2 i^1.

For the case where 1 and 2 are the incoming gluons, and 3 and 4 are
the outgoing gluons, we can write this in terms of the usual Mandelstam
variabless=s 12 =s 34 ,t=s 13 =s 24 , andu=s 14 =s 23 by recalling that
|〈1 2〉|^2 =|[1 2]|^2 =|s 12 |, etc. Let us take the case where gluons 1 and 2
have negative helicity, and 3 and 4 have positive helicity. In this case, we
see from eqs. (81.28) and (81.37) that the numerator in everynonvanishing
partial amplitude is〈1 2〉^4. Then we get

∑
colors
|T|^21 − 2 − 3 + 4 += 2N^2 (N^2 −1)g^4 s^4
(
1
s^2 t^2
+
1
t^2 u^2
+
1
u^2 s^2
)
. (81.43)

We can also sum over helicities. There are six patterns of twopositive
and two negative helicities;−−++ and ++−−yield a factor ofs^4 ,−+−+
and +−+−yieldt^4 , and−++−and +−−+ yieldu^4. The helicity sum is
therefore

∑
colors
helicities
|T|^2 = 4N^2 (N^2 −1)g^4 (s^4 +t^4 +u^4 )
( 1
s^2 t^2
+
1
t^2 u^2
+
1
u^2 s^2
)
. (81.44)

Of course, we really want toaverage (rather than sum) over theinitial
colors and helicities; to do so we must divide eq. (81.44) by 4(N^2 −1)^2.
Next we turn to scattering of quarks and gluons. We consider asingle
type of massless quark: a Dirac field in the N representation of SU(N).

81: Scattering in Quantum Chromodynamics 490

The lagrangian for this field isL=iΨ /DΨ, where the covariant derivative
isDμ=∂μ−(ig/

√
2)Aμ. Thus the color-ordered vertex factor is
iVμ= (ig/
√
2)γμ. (81.45)
To get the color factor, we use the double-line notation, with a single line
for the quark. As an example, consider the process of ̄qq→gg(and its
crossing-related cousins). The contributing color-ordered tree diagrams are
shown in fig. (81.2). The corresponding double-line diagrams are shown in
fig. (81.3); the quark is represented by a single line, with anarrow direction
that matches its charge arrow. To get the color factor, we start with line 2,
and follow the arrows backwards; the result is (Ta^3 Ta^4 )i 2 i^1. The complete
amplitude can then be written as

T =g^2
[
(Ta^3 Ta^4 )i 2 i^1 A(1q ̄, (^2) q, 3 ,4) + (Ta^4 Ta^3 )i 2 i^1 A(1q ̄, (^2) q, 4 ,3)
]
, (81.46)
whereA(1q ̄, (^2) q, 3 ,4) is the appropriate partial amplitude. The subscriptsq
and ̄qindicate the labels that correspond to an outgoing quark andoutgoing
antiquark, respectively.
From our results for spinor electrodynamics in section 60, we know that
a nonzero amplitude requires opposite helicities on the twoends of any
fermion line. Consider, then, the case ofT−+λ 3 λ 4. The partial amplitude
corresponding to the diagrams of fig. (81.2) is
ig^2 A(1− ̄q, 2 +q, 3 ,4) = (ig/

√
2)^2 (1/i)[2|/ε 3 (−p/ 5 /p^25 )/ε 4 | 1 〉
+ (ig/
√
2)[2|/ε 5 | 1 〉iV 345
∣∣
∣εμ
5 ε
ν
5 →ig
μν/s 12. (81.47)
Suppose both gluons have positive helicity. Then using

/ε+(k;q) =
√
2
〈q k〉
(
|k]〈q|+|q〉[k|
)
, (81.48)
we can get both lines of eq. (81.47) to vanish by choosingq 3 =q 4 =p 1.
Similarly, if both gluons have negative helicity, then using

/ε−(k;q) =
√
2
[q k]
(
|k〉[q|+|q]〈k|
)
, (81.49)
we can get both lines of eq. (81.47) to vanish by choosingq 3 =q 4 =p 2. So
the gluons must have opposite helicities to get a nonzero amplitude.
Consider, then, the case ofλ 3 = + andλ 4 =−. We can getV 345 to
vanish by choosingq 3 =k 4 andq 4 =k 3. The partial amplitude is then
given by just the first line of eq. (81.47),

A(1− ̄q, 2 +q, 3 +, 4 −) =^12 [2|/ε 3 +(/p 1 +/k 4 )/ε 4 −| 1 〉/(−s 14 ). (81.50)
81: Scattering in Quantum Chromodynamics 491

Withq 3 =k 4 andq 4 =k 3 , we have

/ε 3 +=
√
2
〈4 3〉
(
| 4 〉[3|+|3]〈 4 |
)
, (81.51)
/ε 4 −=
√
2
[3 4]
(
| 4 〉[3|+|3]〈 4 |
)
. (81.52)

Using the identity
p/=−|p〉[p|−|p]〈p|, (81.53)

eq. (81.50) becomes

A(1−q ̄, 2 +q, 3 +, 4 −) =
[2 3]〈4 1〉[1 3]〈4 1〉
〈4 3〉[3 4]s 14
. (81.54)
In the numerator, we use [1 3]〈4 1〉=−[2 3]〈4 2〉. In the denominator, we
sets 14 =s 23 =〈2 3〉[3 2]. Then we multiply the numerator and denomina-
tor by〈1 2〉, and use [2 3]〈1 2〉=−[4 3]〈1 4〉in the numerator. Finally we
multiply both by〈1 4〉, and rearrange to get

A(1−q ̄, 2 +q, 3 +, 4 −) =
〈1 4〉^3 〈2 4〉
〈1 2〉〈2 3〉〈3 4〉〈4 1〉
. (81.55)
An analogous calculation yields

A(1−q ̄, 2 +q, 3 −, 4 +) =
〈1 3〉^3 〈2 3〉
〈1 2〉〈2 3〉〈3 4〉〈4 1〉
. (81.56)
The remaining nonzero amplitudes are related by complex conjugation.
Now that we have all the partial amplitudes, we can compute the color-
summed|T|^2. To do so, we multiply eq. (81.46) by its complex conjugate,
and use hermiticity of the generator matrices to get
∑

colors
|T|^2 =g^4
[
Tr(TaTbTbTa)
(
|A 3 |^2 +|A 4 |^2
)
+ Tr(TaTbTaTb)
(
A∗ 3 A 4 +A∗ 4 A 3
)]
, (81.57)
whereA 3 ≡A(1q ̄, (^2) q, 3 ,4) andA 4 ≡A(1 ̄q, (^2) q, 4 ,3). The traces are easily
evaluated with the double-line technique of section 80; because the ficti-
tious photon couples to the quark, we must use eq. (81.30) to project it
out. The traces in eq. (81.57) are also easily evaluated withthe group-
theoretic methods of section 70, with the normalization that the index of
the fundamental representation is one: T(N) = 1. Either way, the results
are
Tr(TaTbTbTa) = +(N^2 −1)^2 /N , (81.58)
Tr(TaTbTaTb) =−(N^2 −1)/N. (81.59)

81: Scattering in Quantum Chromodynamics 492

The sum over the four possible helicity patterns (−++−,−+−+, +−−+,
+−+−) is left as an exercise.
Now that we have calculated these scattering amplitudes forquarks
and gluons, an important questions arises: why did we botherto do it?
Quarks and gluons are confined inside colorless bound states, thehadrons,
and so apparently cannot appear as incoming and outgoing particles in a
scattering event.
To answer this question, suppose we collide two hadrons witha center-
of-mass energyE=

√
slarge enough so that the QCD couplinggis small
when renormalized in theMS scheme withμ=E. (In the real world, we
have α≡g^2 / 4 π = 0.12 forμ=MZ = 91 GeV.) Then we can think of
each hadron as being made up of a loose collection of quarks and gluons,
and these parts of a hadron, orpartons, can be treated as independent
participants in scattering processes. In order to extract quantitative results
for hadron scattering (a project beyond the scope of this book), we need
to know how each hadron’s energy and momentum is shared amongits
partons. This is described byparton distribution functions. At present,
these cannot be calculated from first principles, but they have to satisfy
a variety of consistency conditions thatcanbe derived from perturbation
theory, and that relate their values at different energies. These conditions
are well satisfied by current experimental data.

Reference Notes
More detail on how hadron scattering experiments can be compared with
parton scaterring amplitudes can be found inPeskin & Schroeder,Muta,
Quigg, andSterman.

Problems
81.1) Compute the four-gluon partial amplitudeA(1−, 2 +, 3 −, 4 +) directly
from the Feynman diagrams, and verify eq. (81.37).

81.2) Compute the ̄qqggpartial amplitudeA(1−q ̄, 2 +q, 3 −, 4 +) withq 4 =p 1
andq 3 =k 4. Show that, with this choice of the reference momenta,
the first line of eq. (81.47) vanishes. Evaluate the second line, and
verifiy eq. (81.55).

81.3) ComputeA(1−q ̄, 2 +q, 3 −, 4 +), and verify eq. (81.56).

81.4) a) Verify eqs. (81.58) and (81.59) using the double-line notation of
section 80.
b) Compute Tr(TRaTRbTRbTRa) and Tr(TRaTRbTRaTRb) in terms of the index
T(R) and dimensionD(R) of the representation R, and the index

81: Scattering in Quantum Chromodynamics 493

T(A) and dimensionD(A) of the adjoint representation. Verify that
your results reproduce eqs. (81.58) and (81.59).
81.5) Compute the sum over helicities of eq. (81.57). Express your answer
in terms ofs,t, andufor the process ̄qq→gg.

81.6) Consider the partial amplitudeA(1−q ̄, 2 +q, 3 −, 4 +, 5 +). Show that, with
the choiceq 3 =k 2 andq 4 =q 5 =k 1 , there are just two contributing
diagrams. Evaluate them. After some manipulations, you should be
able to put your result in the form

A(1−q ̄, 2 +q, 3 −, 4 +, 5 +) =
〈1 3〉^3 〈2 3〉
〈1 2〉〈2 3〉〈3 4〉〈4 5〉〈5 1〉
. (81.60)
82: Wilson Loops, Lattice Theory, and Confinement 494

82 Wilson Loops, Lattice Theory, and Confinement (29, 73)
Confinement
Prerequisite: 29, 73
In this section, we will contruct a gauge-invariant operator, theWilson loop,
whose vacuum expectation value (VEV for short) can diagnosewhether
or not a gauge theory exhibitsconfinement. A theory isconfining if all
finite-energy states are invariant under a global gauge transformation. U(1)
gauge theory—quantum electrodynamics—isnot confining, because there
are finite-energy states (such as the state of a single electron) that have
nonzero electric charge, and hence change by a phase under a global gauge
transformation.
Confinement is anonperturbativephenomenon; it cannot be seen at any
finite order in the kind of weak-coupling perturbation theory that we have
been doing. (This is why we had no trouble calculating quark and gluon
scattering amplitudes.) In this section, we will introducelattice gauge the-
ory, in which spacetime is replaced by a discrete set of points; the inverse
lattice spacing 1/athen acts as an ultraviolet cutoff (see section 29). This
cutoff theory can be analyzed atstrong coupling, and, as we will see, in
this regime the VEV of the Wilson loop is indicative of confinement. The
outstanding question is whether this phenomenon persists as we simul-
taneously lower the coupling and increase the ultraviolet cutoff (with the
relationship between the two governed by the beta function), or whether we
encounter aphase transition, signalled by a sudden change in the behavior
of the Wilson loop VEV.
We take the gauge group to be SU(N). Consider two spacetime points
xμandxμ+εμ, whereεμis infinitesimal. Define theWilson link

W(x+ε,x)≡exp[igεμAμ(x)], (82.1)
whereAμ(x) is anN×N matrix-valued traceless hermitian gauge field.
Sinceεis infinitesimal, we also have

W(x+ε,x) =I+igεμAμ(x) +O(ε^2 ). (82.2)
Let us determine the behavior of the Wilson link under a gaugetrans-
formation. Using the gauge transformation ofAμ(x) from section 69, we
find

W(x+ε,x)→1 +igεμU(x)Aμ(x)U†(x)−εμU(x)∂μU†(x), (82.3)
whereU(x) is a spacetime-dependent special unitary matrix. SinceUU†=
1, we have−U∂μU†= +(∂μU)U†; thus we can rewrite eq. (82.3) as

W(x+ε,x)→
(
(1 +εμ∂μ)U(x)
)
U†(x) +igεμU(x)Aμ(x)U†(x). (82.4)
82: Wilson Loops, Lattice Theory, and Confinement 495

In the first term, we can use (1 +εμ∂μ)U(x) =U(x+ε) +O(ε^2 ). In the
second term, which already contains an explicit factor ofεμ, we can replace
U(x) withU(x+ε) at the cost of anO(ε^2 ) error. Then we get

W(x+ε,x)→U(x+ε)
(
1 +igεμAμ(x)
)
U†(x), (82.5)
which is equivalent to

W(x+ε,x)→U(x+ε)W(x+ε,x)U†(x). (82.6)
Note also that eq. (82.1) impliesW†(x+ε,x) = W(x−ε,x). We can
shiftxtox+εat the cost of anO(ε^2 ) error, and so

W†(x+ε,x) =W(x,x+ε), (82.7)
which is consistent with eq. (82.6).
Now consider mutiplying together a string of Wilson links, specified by
a starting pointxandnsequential infinitesimal displacement vectorsεj.
The ordered set ofε’s defines apathPthrough spacetime that starts atx
and ends aty=x+ε 1 +...+εn. TheWilson linefor this path is

WP(y,x)≡W(y,y−εn)...W(x+ε 1 +ε 2 ,x+ε 1 )W(x+ε 1 ,x). (82.8)
Using eq. (82.6) and the unitarity of U(x), we see that, under a gauge
transformation, the Wilson line transforms as

WP(y,x)→U(y)WP(y,x)U†(x). (82.9)
Also, since hermitian conjugation reverses the order of the product in
eq. (82.8), using eq. (82.7) yields

WP†(y,x) =W−P(x,y), (82.10)
where−Pdenotes the reverse of the pathP.
Now consider a path that returns to its starting point, forming a closed,
oriented curveCin spacetime. TheWilson loopis the trace of the Wilson
line for this path,
WC≡TrWC(x,x). (82.11)

Using eq. (82.9), we see that the Wilson loop isgauge invariant,

WC→WC. (82.12)
Also, eq. (82.10) implies
WC†=W−C, (82.13)

82: Wilson Loops, Lattice Theory, and Confinement 496

where−Cdenotes the curveCtraversed in the opposite direction.
To gain some intuition, we will calculate〈 0 |WC| 0 〉for U(1) gauge theory,
without charged fields. This is simply a free-field theory, and the calculation
can be done exactly.
In order to avoid dealing withiǫissues, it is convenient to make a Wick
rotation to euclidean spacetime (see section 29). The action is then

S=
∫
d^4 x^14 FμνFμν, (82.14)
whereFμν=∂μAν−∂νAμ. The VEV of the Wilson loop is now given by
the path integral

〈 0 |WC| 0 〉=
∫
DA eig
∮
CdxμAμe−S. (82.15)
If we formally identifyg

∮
Cdxμas a currentJμ(x), we can apply our results
for the path integral from section 57. After including a factor ofifrom the
Wick rotation, we get

〈 0 |WC| 0 〉= exp
[
−^12 g^2
∮
C
dxμ
∮
C
dyν∆μν(x−y)
]
, (82.16)
where ∆μν(x−y) is the photon propagator in euclidean spacetime. In Feyn-
man gauge, we have

∆μν(x−y) =δμν
∫
d^4 k
(2π)^4
eik·(x−y)
k^2
=δμν
4 π
(2π)^4
∫∞
0
k^3 dk
k^2
∫π
0
dθsin^2 θeik|x−y|cosθ
=δμν
4 π
(2π)^4
∫∞
0
k^3 dk
k^2
πJ 1 (k|x−y|)
k|x−y|
=
δμν
4 π^2 (x−y)^2
∫∞
0
duJ 1 (u)
=
δμν
4 π^2 (x−y)^2
, (82.17)
whereJ 1 (u) is a Bessel function. Since ∆μν(x−y) depends only onx−y,
the double line integral in eq. (82.16) will yield a factor ofthe perimeterP
of the curveC. There is also an ultraviolet divergence asxapproachesy;
we will cut this off at a length scalea. The result is then

〈 0 |WC| 0 〉= exp[−( ̃cg^2 /a)P], (82.18)
82: Wilson Loops, Lattice Theory, and Confinement 497

where ̃cis a numerical constant that depends on the shape ofCand the de-
tails of the cutoff procedure. This behavior of the Wilson loop in euclidean
spacetime—exponential decay with the length of the perimeter—is called
theperimeter law. It is indicative of unconfined charges.
We can gain more insight into the meaning of〈 0 |WC| 0 〉by takingC
to be a rectangle, with lengthT in the time direction andRin a space
direction, wherea ≪R ≪T. (Of course, in euclidean spacetime, the
choice of the time direction is an arbitrary convention.) The reason for
this particular shape is that the currentg

∮
Cdxμcorresponds to a point
charge moving along the curveC. When the particle is moving backwards
in time, the associated minus sign is equivalent to a change in the sign of
its charge. So when we compute〈 0 |WC| 0 〉, we are doing the path integral
in the presence of a pair of point charges with opposite sign,separated by
a distanceR, that exists for a timeT. On general principles (see section
6), this path integral is proportional to exp(−EpairT), whereEpairis the
ground-state energy of the quantum electrodynamic field in the presence of
the charged particle pair.
We now turn to the calculation. If bothxandyare on the same side
of the rectangle, we find

∫L
0
∫L
0
dxdy
(x−y)^2
= 2L/a−2 ln(L/a) +O(1), (82.19)
whereLis the length of the side (eitherRorT), and theO(1) term is a
numerical constant that depends on the details of the short-distance cutoff.
If xandy are on perpendicular sides, the double line integral is zero,
because thendx·dy= 0. Ifxis on one short side andyon the other, the
integral evaluates toR^2 /T^2 , and this we can neglect. Finally, ifxis on one
long side andyis on the other, we have

∫T
0
∫T
0
dxdy
(x−y)^2 +R^2
=πT/R−2 ln(T/R)−2 +O(R^2 /T^2 ). (82.20)
Adding up all these contributions, we find in the limit of largeT that
∮

C
∮
C
dx·dy
(x−y)^2
=
(
4 /a− 2 π/R
)
T+O(lnT). (82.21)
Combining this with eqs. (82.16) and (82.17), and settingα=g^2 / 4 π, we
find
〈 0 |WC| 0 〉= exp

[
−
(
2 α
πa
−
α
R
)
T
]
. (82.22)

Comparing this with the general expectation〈 0 |WC| 0 〉 ∝exp(−EpairT),
we find a cutoff dependent contribution toEpairthat represents a divergent

82: Wilson Loops, Lattice Theory, and Confinement 498

2
x
1
Figure 82.1: The minimal Wilson loop on a hypercubic latticegoes around
an elementary plaquette; this one lies in the 1-2 plane.

self-energy for each point particle, plus the Coulomb potential energy for
the pair,V(R) =−α/R.
In the nonabelian case, where there are interactions among the gluons,
we must expand everything in powers ofg. Then we find

〈 0 |WC| 0 〉= Tr
[
1 −^12 g^2 TaTa
∮
C
dxμ
∮
C
dyν∆μν(x−y) +O(g^4 )
]
. (82.23)

SinceTaTaequals the quadratic CasimirC(N) for the fundamental repre-
sentation (times an identity matrix), we see that to leadingorder ing^2 we
simply reproduce the results of the abelian case, but withg^2 →g^2 C(N).
We can also consider a Wilson loop in a different representation by setting
Aμ(x) =Aaμ(x)TRa. Then, at leading order, we get a factor ofC(R) instead
ofC(N). Perturbative corrections can be computed via standardFeynman
diagrams with gluon lines that, in position space, have at least one end on
the curveC.
Next we turn to a strong coupling analysis. We begin by constructing
alattice actionfor nonabelian gauge theory. Consider a hypercubic lattice
of points in four-dimensional euclidean spacetime, with alattice spacinga
between nearest-neighbor points. The smallest Wilson loopwe can make
on this lattice goes around an elementary square orplaquette, as shown in
fig. (82.1). Letε 1 andε 2 be vectors of lengthain the 1 and 2 directions,
and letxbe the point at the center of the plaquette. Using the center of
each link as the argument of the gauge field, and using the lower-left corner
as the starting point, we have (multiplying the Wilson linksfrom right to
left along the path)

Wplaq= Tre−igaA^2 (x−ε^1 /2)e−igaA^1 (x+ε^2 /2)e+igaA^2 (x+ε^1 /2)e+igaA^1 (x−ε^2 /2).
(82.24)
If we now treat the gauge field as smooth and expand ina, we get

Wplaq= Tre−igaA^2 (x)+iga
(^2) ∂ 1 A 2 (x)/2+...
e−igaA^1 (x)−iga
(^2) ∂ 2 A 1 (x)/2+...
×e+igaA^2 (x)+iga
(^2) ∂ 1 A 2 (x)/2+...
e+igaA^1 (x)−iga
(^2) ∂ 2 A 1 (x)/2+...

. (82.25)

82: Wilson Loops, Lattice Theory, and Confinement 499

Next we useeAeB=eA+B+[A,B]/2+...to combine the two exponential factors
on the first line of eq. (82.25), and also the two exponential factors on the
second line. Then we use this formula once again to combine the two results.
We get
Wplaq= Tre+iga

(^2) (∂ 1 A 2 −∂ 2 A 1 −ig[A 1 ,A 2 ])+...
, (82.26)
where all fields are evaluated atx. If we now takeWplaq+W−plaqand
expand the exponentials, we find
Wplaq+W−plaq= 2N−g^2 a^4 TrF 122 +... , (82.27)
whereF 12 =∂ 1 A 2 −∂ 2 A 1 −ig[A 1 ,A 2 ] is the Yang–Mills field strength. From
eq. (82.27), we conclude that an appropriate action for Yang–Mills theory
on a euclidean spacetime lattice is
S=−

1
2 g^2
∑
plaq
Wplaq, (82.28)
where the sum includes both orientations of all plaquettes. EachWplaqis
expressed as the trace of the product of four special unitaryN×Nmatrices,
one for each oriented link in the plaquette. IfU is the matrix associated
with one orientation of a particular link, thenU†is the matrix associated
with the opposite orientation of that link. The path integral for thislattice
gauge theoryis

Z=
∫
DU e−S, (82.29)
where
DU=

∏
links
dUlink, (82.30)
anddUis theHaar measurefor a special unitary matrix. The Haar measure
is invariant under the transformationU→V U, whereV is a constant spe-
cial unitary matrix, and is normalized via

∫
dU= 1; this fixes it uniquely.
ForN≥3, it obeys
∫
dU Uij= 0, (82.31)
∫
dU UijUkl= 0, (82.32)
∫
dU UijUkl∗ =N^1 δikδjl, (82.33)

which is all we will need to know.
Now consider a Wilson loop, expressed as the trace of the product of
theU’s associated with the oriented links that form a closed curveC. For
simplicity, we take this curve to lie in a plane. We have

〈 0 |WC| 0 〉=Z−^1
∫
DU WCe−S. (82.34)
82: Wilson Loops, Lattice Theory, and Confinement 500

We will evaluate eq. (82.34) in thestrong coupling limitby expandinge−S
in powers of 1/g^2. At zeroth order,e−S→1; then eq. (82.31) tells us that
the integral over every link inCvanishes. To get a nonzero result, we need
to have a correspondingU†from the expansion ofe−S. This can only come
from a plaquette containing that link. But then the integralover the other
links of this plaquette will vanish, unless there is a compensatingU†for
each of them. We conclude that a nonzero result for〈 0 |WC| 0 〉requires us
to fill the interior ofCwith plaquettes from the expansion ofe−S. Since
each plaquette is accompanied by a factor of 1/g^2 , we have

〈 0 |WC| 0 〉∼(1/g^2 )A/a
2
, (82.35)
whereAis theareaof the surface bounded byC, andA/a^2 is the number
of plaquettes in this surface. Eq. (82.35) yields thearea law for a Wilson
loop,
〈 0 |WC| 0 〉∝e−τA, (82.36)

where
τ=c(g)/a^2 (82.37)

is thestring tension. In the strong coupling limit,c(g) = ln(g^2 ) +O(1).
The area law for the Wilson loop implies confinement. To see why,
let us again consider a rectangular loop with areaA=RT. Comparing
eq. (82.36) with the general expectation〈 0 |WC| 0 〉 ∝exp(−EpairT), we see
thatEpair=V(R) =τR. This corresponds to alinear potentialbetween
nonabelian point charges in the fundamental representation. It takes an
infinite amount of energy to separate these charges by an infinite distance;
the charges are thereforeconfined. The coefficientτofRinV(R) is called
the string tension because a linear potential is what we get from two points
joined by a string with a fixed energy per unit length; the energy per unit
length of a string is its tension.
The string tensionτ is a physical quantity that should remain fixed
as we remove the cutoff by loweringa. Thus lowering arequires us to
lowerg. The outstanding question is whetherc(g) reaches zero at a finite,
nonzero value ofg. If so, at this point there is aphase transition to an
unconfined phase with zero string tension. This has been proven to be the
case for abelian gauge theory (which also exhibits an area law at strong
coupling, by the identical argument). In nonabelian gauge theory, on the
other hand, analytic and numerical evidence strongly suggests thatc(g)
remains nonzero for all nonzero values ofg.
At smallaand smallg, the behavior ofgas a function ofais governed
by the beta function,β(g) =−adg/da. (The minus sign arises because the
ultraviolet cutoff isa−^1 .) Requiringτto be independent ofayields

c′(g) =−^12 β(g)c(g). (82.38)
82: Wilson Loops, Lattice Theory, and Confinement 501

At smallg, we have
β(g) =−b 1 g^3 +O(g^5 ), (82.39)

whereb 1 = 11N/ 48 π^2 for SU(N) gauge theory without quarks. Solving for
c(g) yields
c(g) =Cexp(1/b 1 g^2 ), (82.40)

whereCis an integration constant, which is nonzero if there is no phase
transition. In this case, at smallg, the string tension has the form

τ=Cexp(1/b 1 g^2 )/a^2. (82.41)
We then want to take thecontinuum limitofa→0 andg→0 withτheld
fixed.
Note that eq. (82.41) shows that the string tension, at weak coupling,
is not analytic ing, and so cannot be computed via the Taylor expansion
ingthat is provided by conventional weak-coupling perturbation theory.
Instead, the path integrals of eqs. (82.29) and (82.34) can be performed on
a finite-size lattice via numerical integration. The limiting factor in such a
calculation is computer resources.

Reference Notes
An introduction to lattice theory is given inSmit.

Problems
82.1) LetCbe a circle of radiusR. Evaluate the constant ̃cin eq. (82.18),
whereP= 2πRis the circumference of the circle. Replace 1/(x−y)^2
with zero when|x−y|< a. Assumea≪R.

83: Chiral Symmetry Breaking 502

83 Chiral Symmetry Breaking (76, 82)
Prerequisite: 76, 82
In the previous section, we discussed confinement in Yang–Mills theory
without quarks. In the real world, there are six differentflavorsof quark;
see Table 1. Each flavor has a different mass, and is represented by a Dirac
field in the fundamental or 3 representation of the color group SU(3). Such
a Dirac field is equivalent to two left-handed Weyl fields, onein the funda-
mental representation, and one in the antifundamental or3 representation.
The lightest quarks are the up and down quarks, with masses ofa few
MeV. These masses are small, in the following sense. The gauge coupling
gof QCD becomes large at low energies. If we truncate the beta function
after some number of terms (in practice, four or fewer), and integrate it,
we find thatgbecomes infinite at some finite, nonzero value of theMS
parameterμ; this value is called ΛQCD. Measurements of the strength of
the gauge coupling at high energies imply ΛQCD ∼ 0 .2 GeV. The up and
down quark masses are much less than ΛQCD. We can therefore begin with
the approximation that the up and down quarks are massless. The mass of
the strange quark is also somewhat less than ΛQCD. It is sometimes useful
(though clearly less justified) to treat the strange quark asmassless as well.
If we are interested in hadron physics at energies below∼1 GeV, we can
ignore the charm, bottom, and top quarks entirely; we will also ignore the
strange quark for now. Let us, then, consider QCD withnF= 2 flavors
of massless quarks. We then have left-handed Weyl fieldsχαi, whereα=
1 , 2 ,3 is a color index for the 3 representation, andi= 1,2 is a flavor index,
and left-handed Weyl fieldsξα ̄ı, whereα= 1, 2 ,3 is a color index for the
3 representation, and ̄ı= 1,2 is a flavor index; we distinguish this flavor
index from the one for theχ’s by putting a bar over it, and we write it as
a superscript for later notational convenience. We suppress the undotted
spinor index carried by bothχandξ. The lagrangian is

L=iχ†αi ̄σμ(Dμ)αβχβi+iξ ̄†ıασ ̄μ(D ̄μ)αβξβ ̄ı−^14 FaμνFμνa , (83.1)
whereDμ=∂μ−igT 3 aAaμandD ̄μ=∂μ−igT 3 aAaμ, with (T 3 a)αβ=−(T 3 a)βα.
In addition to the SU(3) color gauge symmetry, this lagrangian has a global
U(2)×U(2) flavor symmetry: Lis invariant under

χαi→Lijχαj, (83.2)
ξα ̄ı→(R∗) ̄ı ̄ξα ̄, (83.3)
whereLandR∗are independent 2×2 constant unitary matrices. (The
complex conjugation ofRis a notational convention that turns out to be

83: Chiral Symmetry Breaking 503

name symbol mass Q
(GeV)
up u 0.0017 +2/ 3
down d 0.0039 − 1 / 3
strange s 0.076 − 1 / 3
charm c 1.3 +2/ 3
bottom b 4.3 − 1 / 3
top t 178 +2/ 3
Table 1: The six flavors of quark. Each flavor is represented bya Dirac
field in the 3 representation of the color group SU(3). Qis the electric
charge in units of the proton charge. Masses are approximate, and areMS
parameters. For theu,d, andsquarks, theMS scaleμis taken to be 2 GeV.
For thec,b, andtquarks,μis taken to be equal to the corresponding mass;
e.g., the bottom quark mass is 4.3 GeV whenμ= 4.3 GeV.

convenient.) In terms of the Dirac field

Ψαi=
(
χαi
ξ†α ̄ı
)
, (83.4)
eqs. (83.2) and (83.3) read

PLΨαi→LijPLΨαi, (83.5)
PRΨα ̄ı→R ̄ı ̄PRΨα ̄, (83.6)
wherePL,R=^12 (1∓γ 5 ). Thus the global flavor symmetry is often called
U(2)L×U(2)R. A symmetry that treats the left- and right-handed parts of
a Dirac field differently is said to bechiral.
However, there is an anomaly in the axial U(1) symmetry corresponding
toL=R∗=eiαI(which is equivalent to Ψ→e−iαγ^5 Ψ for the Dirac field).
Thus the nonanomalous global flavor symmetry is SU(2)L×SU(2)R×U(1)V,
where V stands for vector. The U(1)V transformation corresponds to
L =R =e−iαI, or equivalently Ψ →e−iαΨ. The corresponding con-
served charge isquark number, the number of quarks minus the number of
antiquarks; this is one third of thebaryon number, the number of baryons
minus the number of antibaryons. (Baryonsare color-singlet bound states
of three quarks; the proton and neuton are baryons. Mesons are color-
singlet bound states of a quark and an antiquark; pions are mesons.)
Thus, U(1)V results in classification of hadrons by their baryon num-
ber. How is the SU(2)L×SU(2)Rsymmetry realized in nature? The vector

83: Chiral Symmetry Breaking 504

subgroup SU(2)V, obtained by settingR=Lin eq. (83.3), is known asiso-
topic spinorisospinsymmetry. Hadrons clearly come in representations
of SU(2)V: the lightest spin-one-half hadrons (the proton, mass 0.938 GeV,
and the neutron, mass 0.940 GeV) form a doublet or 2 representation, while
the lightest spin-zero hadrons (theπ^0 , mass 0.135 GeV, and theπ±, mass
0.140 GeV) form a triplet or 3 representation. Isospin is notan exact sym-
metry; it is violated by the small mass difference between theup and down
quarks, and by electromagnetism. Thus we see small differences in the
masses of the hadrons assigned to a particular isotopic multiplet.
The role of the axial part of the SU(2)L×SU(2)Rsymmetry, obtained
by settingR=L†in eq. (83.3), is harder to identify. The hadrons do not
appear to be classified into multiplets by a second SU(2) symmetry group.
In particular, there is no evidence for a classification thatdistinguishes the
left- and right-handed components of spin-one-half hadrons like the proton
and neutron.
Reconciliation of these observations with the SU(2)L×SU(2)Rsymmetry
of the underlying lagrangian is only possible if the axial generators are
spontaneously broken. The three pions (which have spin zero, odd parity,
and are by far the lightest hadrons) are then identified as thecorresponding
Goldstone bosons. They are not exactly massless (and hence are sometimes
calledpseudogoldstone bosons) because the SU(2)L×SU(2)Rsymmetry is,
as we just discussed, not exact.
To spontaneously break the axial part of the SU(2)L×SU(2)R, some op-
erator that transforms nontrivially under it must acquire anonzero vacuum
expectation value, or VEV for short. To avoid spontaneous breakdown of
Lorentz invariance, this operator must be a Lorentz scalar,and to avoid
spontaneous breakdown of the SU(3) gauge symmetry, it must be a color
singlet. Since we have no fundamental scalar fields that could acquire a
nonzero VEV, we must turn tocomposite fieldsinstead. The simplest can-
didate isχaαiξαa ̄=Ψα ̄PLΨαi, whereais an undotted spinor index. (The
product of two fields is generically singular, and a renormalization scheme
must be specified to define it.) We assume that

〈 0 |χaαiξαa ̄| 0 〉=−v^3 δi ̄, (83.7)
where v is a parameter with dimensions of mass. Its numerical value
depends on the renormalization scheme; forMS withμ = 2 GeV,v ≃
0 .23 GeV.
To see that thisfermion condensatedoes the job of breaking the axial
generators of SU(2)L×SU(2)Rwhile preserving the vector generators, we
note that, under the transformation of eqs. (83.2) and (83.3),

〈 0 |χaαiξaα ̄| 0 〉 →Lik(R∗) ̄ ̄n〈 0 |χaαkξaα ̄n| 0 〉
83: Chiral Symmetry Breaking 505

→ −v^3 (LR†)i ̄, (83.8)
where we used eq. (83.7) to get the second line. If we takeR =L, cor-
responding to an SU(2)V transformation, the right-hand side of eq. (83.8)
is unchanged from its value in eq. (83.7). This signifies thatSU(2)V [and
also U(1)V] is unbroken. However, for a more general transformation with
R 6 =L, the right-hand side of eq. (83.8) does not match that of eq. (83.7),
signifying the spontaneous breakdown of the axial generators.
Eq. (83.7) isnonperturbative:〈 0 |χaαiξαa ̄| 0 〉vanishes at tree level. Pertur-
bative corrections then also vanish, because of the chiral flavor symmetry
of the lagrangian. Thus the value ofvis not accessible in perturbation the-
ory. On general grounds, we expectv∼ΛQCD, since ΛQCDis the only mass
scale in the theory when the quarks are massless. Similarly,ΛQCDsets the
scale for the masses of all the hadrons that are not pseudogoldstone bosons,
including the proton and neutron.
We can construct a low-energy effective lagrangian for the three pseu-
dogoldstone bosons (to be identified as the pions) in the following way. We
allow the orientation in flavor space of the VEV ofχaαiξaα ̄to vary slowly as
a function of spacetime. That is, in place of eq. (83.7), we write

〈 0 |χaαi(x)ξaα ̄(x)| 0 〉=−v^3 Ui ̄(x), (83.9)
whereU(x) is a spacetime dependent unitary matrix. We can write it as

U(x) = exp[2iπa(x)Ta/fπ], (83.10)
whereTa =^12 σa witha = 1, 2 ,3 are the generator matrices of SU(2),
πa(x) are three real scalar fields to be identified with the pions, andfπis
a parameter with dimensions of mass, thepion decay constant. We do not
include a fourth generator matrix proportional to the identity, since the
corresponding field would be the Goldstone boson for the U(1)Asymmetry
that is eliminated by the anomaly. Equivalently, we requiredetU(x) = 1.
We will think ofU(x) as an effective, low energy field. Its lagrangian
should be the most general one that is consistent with the underlying
SU(2)L×SU(2)R symmetry.^1 Under a general SU(2)L×SU(2)R trans-
formation, we have
U(x)→LU(x)R†, (83.11)

whereLandRare independent special unitary matrices. We can organize
the terms in the effective lagrangian forU(x) (also known as thechiral
lagrangian) by the number of derivatives they contain. BecauseU†U= 1,

(^1) U(1)Vacts trivially onU(x), and so we need not be concerned with it.

83: Chiral Symmetry Breaking 506

there are no terms with no derivatives. There is one term withtwo (all
others being equivalent after integrations by parts),

L=−^14 fπ^2 Tr∂μU†∂μU. (83.12)
If we substitute in eq. (83.10) forU, and expand in inverse powers offπ,
we find

L=−^12 ∂μπa∂μπa+^16 fπ−^2 (πaπa∂μπb∂μπb−πaπb∂μπb∂μπa) +... .(83.13)
Thus the pion fields are conventionally normalized, and theyhave interac-
tions that are dictated by the general form of eq. (83.12). These interactions
lead to Feynman vertices that contain factors of momentapdivided byfπ.
Therefore, we can think ofp/fπas an expansion parameter. Of course,
we should also add toLall possible inequivalent terms with four or more
derivatives, with coefficients that include inverse powers offπ. These will
lead to more vertices, but their effects will be suppressed byadditional
powers ofp/fπ. Comparison with experiment then yieldsfπ= 92.4 MeV.
(In practice, the value offπis more readily determined from the decay rate
of the pion via the weak interaction; see section 90 and problem 48.5.)
This value forfπmay seem low; it is, for example, less than the mass
of the “almost masless” pions. However, it turns out that tree and loop
diagrams contribute roughly equally to any particular process if each extra
derivative inLis accompanied by a factor of (4πfπ)−^1 rather thatfπ−^1 , and
each loop momentum is cut off at 4πfπ. Thus it is 4πfπ∼1 GeV that sets
the scale of the interactions, rather thanfπ∼100 MeV.
Now let us consider the effect of including the small masses for the up
and down quarks. The most general mass term we can add to the lagrangian
is

Lmass=−ξα ̄M ̄iχαi+ h.c.
=−M ̄iχαiξα ̄+ h.c.
=−TrMχαξα+ h.c. , (83.14)
whereM is a complex 2×2 matrix. By making an SU(2)L×SU(2)R
transformation, we can bringMto the form

M=
(
mu 0
0 md
)
e−iθ/^2 , (83.15)
wheremu andmd are real and positive. We cannot remove the overall
phaseθ, however, without making a forbidden U(1)A transformation. A

83: Chiral Symmetry Breaking 507

nonzero value ofθhas physical consequences, as we will discuss in section

For now, we note that experimental observations fix|θ|< 10 −^9 , and so
we will setθ= 0 on this phenomenological basis.
Next, we replaceχαξαin eq. (83.14) with its spacetime dependent VEV,
eq. (83.7). The result is a term in the chiral lagrangian thatincorporates
the leading effect of the quark masses,
Lmass=v^3 Tr(MU+M†U†). (83.16)
Here we continue to distinguishMandM†, even though, withθ= 0, they
are the same matrix. If we think ofMas transforming asM→RML†,
whileUtransforms asU→LUR†, then TrMUis formally invariant. We
then require all terms in the chiral lagrangian to exhibit this formal invari-
ance.
If we expandLmassin inverse powers offπ, and useM†=M, we find

Lmass=−4(v^3 /fπ^2 ) Tr(MTaTb)πaπb+...
=−2(v^3 /fπ^2 ) Tr(M{Ta,Tb})πaπb+...
=−(v^3 /fπ^2 )(TrM)πaπa+.... (83.17)
We used the SU(2) relation{Ta,Tb}=^12 δab to get the last line. From
eq. (83.17), we see that all three pions have the same mass, given by the
Gell-Mann–Oakes–Renner relation,

m^2 π= 2(mu+md)v^3 /fπ^2. (83.18)
On the right-hand side, the quark masses andv^3 depend on the renormaliza-
tion scheme, but their product does not. In the real world, electromagnetic
interactions raise the mass of theπ±slightly above that of theπ^0.
This framework is easily expanded to include the strange quark. The
three pions (π+,π−, mass 0.140 GeV;π^0 , mass 0.135 GeV), the four kaons
(K+,K−, mass 0.494 GeV;K^0 ,K^0 , mass 0.498 GeV), and the eta (η, mass
0 .548 GeV) are identified as the eight expected Goldstone bosons. We can
assemble them into the hermitian matrix

Π≡πaTa/fπ=
1
2 fπ



π^0 +√^13 η
√
2 π+
√
2 K+
√
2 π− −π^0 +√^13 η
√
2 K^0
√
2 K−
√
2 K^0 −√^23 η


. (83.19)
The second line of eq. (83.17) still applies, but now theTa’s are the genera-
tors of SU(3), andMincludes a third diagonal entry for the strange quark
mass. We leave the details to the problems.

83: Chiral Symmetry Breaking 508

Next we turn to the coupling of the pions to the nucleons (the proton
and neutron). We define a Dirac field Ni, whereN 1 =p(the proton)
andN 2 =n(the neutron). We assume that, under an SU(2)L×SU(2)R
transformation,

PLNi→LijPLNj, (83.20)
PRN ̄ı→R ̄ı ̄PRN ̄. (83.21)
The standard Dirac kinetic termiN/∂Nis then SU(2)L×SU(2)Rinvariant,
but the standard mass termmNNNis not. (HeremNis the value of the
nucleon mass in the limit of zero up and down quark masses.) However,
we can construct an invariant mass term by including appropriate factors
ofU andU†,
Lmass=−mNN(U†PL+UPR)N. (83.22)

There is one other parity, time-reversal, and SU(2)L×SU(2)R invariant
term with one derivative. Including this term, we have

L=iN∂N/ −mNN(U†PL+UPR)N
−^12 (gA−1)iNγμ(U∂μU†PL+U†∂μUPR)N , (83.23)
wheregA= 1.27 is theaxial vector coupling. Its value is determined from
the decay rate of the neutron via the weak interaction; see section 90.
The form of the lagrangian in eq. (83.23) is somewhat awkward. It can
be simplified by first defining

u(x)≡exp[iπa(x)Ta/fπ], (83.24)
so thatU(x)≡u^2 (x). Then we define a new nucleon field

N ≡(u†PL+uPR)N. (83.25)
(This is afield redefinition in the sense of problem 11.5.) Equivalently,
using the unitarity ofu, we have

N= (uPL+u†PR)N. (83.26)
Using eq. (83.26) in eq. (83.23), along with the identities∂μU = (∂μu)u+
u(∂μu), (∂μu†)u=−u†(∂μu), etc., we ultimately find

L=iN∂/N −mNNN+N/vN −gAN/aγ 5 N, (83.27)
where we have defined the hermitian vector fields

vμ≡^12 i[u†(∂μu) +u(∂μu†)], (83.28)
aμ≡^12 i[u†(∂μu)−u(∂μu†)]. (83.29)
83: Chiral Symmetry Breaking 509

If we now expanduandu†in inverse powers offπ, we get

L=iN/∂N −mNNN+ (gA/fπ)∂μπaNTaγμγ 5 N+.... (83.30)
We can integrate by parts in the interaction term to put the derivative on
theNandNfields. Then, if we consider a process where an off-shell pion
is scattered by an on-shell nucleon, we can use the Dirac equation to replace
the derivatives ofNandN with factors ofmN. We then find a coupling
of the pion to an on-shell nucleon of the form

LπNN=−igπNNπaNσaγ 5 N, (83.31)
where we have set Ta =^12 σa, and identified the pion-nucleon coupling
constant,
gπNN=gAmN/fπ. (83.32)

The value ofgπNNcan be determined from measurements of the neutron-
proton scattering cross section, assuming that it is dominated by pion ex-
change; the result isgπNN= 13.5. Eq. (83.32), known as theGoldberger–
Treiman relation, is then satisfied to within about 5%.

Reference Notes
The chiral lagrangian is treated inGeorgi,Ramond II, andWeinberg II.
Light quark masses are taken fromMILC.

Problems
83.1) Suppose that the color group is SO(3) rather than SU(3), and that
each quark flavor is represented by a Dirac field in the 3 representation
of SO(3).
a) With nFflavors of massless quarks, what is the nonanomalous
flavor symmetry group?
b) Assume the formation of a color-singlet, Lorentz scalar,fermion
condensate. Assume that it preserves the largest possible unbroken
subgroup of the flavor symmetry. What is this unbroken subgroup?
c) For the casenF= 2, how many massless Goldstone bosons are
there?
d) Now suppose that the color group is SU(2) rather than SU(3),
and that each quark flavor is represented by a Dirac field in the 2
representation of SU(2). Repeat parts (a), (b), and (c) for this case.
Hint: at least one of the answers is different!

83: Chiral Symmetry Breaking 510

83.2) Why is there a minus sign on the right-hand side of eq. (83.7)?

83.3) Verify that eq. (83.13) follows from eq. (83.12).

83.4) Use eqs. (83.12) and (83.16) to compute the tree-levelcontribution to
the scattering amplitude forπaπb→πcπd. Work in the isospin limit,
mu=md≡m. Express your answer in terms of the Mandelstam
variables and the pion massmπ.

83.5) Verify that eq. (83.27) follows from eqs. (83.26) and eq. (83.23).

83.6) Consider the case of three light quark flavors, with massesmu,md,
andms.
a) Find the masses-squared of the eight pseudogoldstone bosons. Take
the limitmu,d≪ms, and drop terms that are of orderm^2 u,d/ms.
b) Assume thatm^2 π±andm^2 K±each receive an electromagnetic con-
tribution; to zeroth order in the quark masses, this contribution is the
same for both, but the comparatively large strange quark mass results
in an electromagnetic contribution tom^2 K±that is roughly twice as
large as the electromagnetic contribution ∆m^2 EM tom^2 π±. Use the
observed masses of theπ±,π^0 ,K±, andK^0 to computemuv^3 /fπ^2 ,
mdv^3 /fπ^2 ,msv^3 /fπ^2 , and ∆m^2 EM.
c) Compute the quark mass ratiosmu/mdandms/md.
d) Use your results from part (b) to predict theηmass. How good is
your prediction?

83.7) Suppose that the U(1)Asymmetry is not anomalous, so that we must
include a ninth Goldstone boson. We can write

U(x) = exp[ 2iπa(x)Ta/fπ+iπ^9 (x)/f 9 ]. (83.33)
The ninth Goldstone boson is given its own decay constantf 9 , since
there is no symmetry that forces it to be equal tofπ. We write the
two-derivative terms in the lagrangian as
L=−^14 fπ^2 Tr∂μU†∂μU−^14 F^2 ∂μ(detU†)∂μ(detU). (83.34)
a) By requiring all nine Goldstone fields to have canonical kinetic
terms, determineFin terms offπandf 9.
b) To simplify the analysis, letmu=md≡m≪ms. Find the masses
of the nine pseudogoldstone bosons. Identify the three lightest as the
pions, and call their massmπ. Show that another one of the nine
has a mass less than or equal to
√
3 mπ. (The nonexistence of such a
83: Chiral Symmetry Breaking 511

particle in nature isthe U(1) problem; the axial anomaly solves this
problem.)
83.8) a) Write down all possible parity and time-reversal invariant terms
with no derviatives that are bilinear in the nucleon fieldNand that
have one factor of the quark mass matrixM.
b) Reexpress your result in terms of the nucleon fieldN.
c) Use the observed neutron-proton mass difference, mn−mp =
1 .293 MeV, and themu/mdratio you found in problem 83.6, to de-
temine as much as you can about the coefficients of the terms wrote
down. (Ignore the mass difference due to electromagnetism.)

84: Spontaneous Breaking of Gauge Symmetries 512

84 Spontaneous Breaking of Gauge Symmetries (32, 70)
Symmetries
Prerequisite: 32, 70
Consider scalar electrodynamics, specified by the lagrangian

L=−(Dμφ)†Dμφ−V(φ)−^14 FμνFμν, (84.1)
whereφis a complex scalar field,Dμ=∂μ−igAμ, and

V(φ) =m^2 φ†φ+^14 λ(φ†φ)^2. (84.2)
(We call the gauge coupling constantgrather thanebecause we are using
this theory as a formal example rather than a physical model.) So far we
have always takenm^2 >0, but now let us considerm^2 <0. We analyzed
this model in the absence of the gauge field in section 32. Classically, the
field has a nonzero vacuum expectation value (VEV for short),given by

〈 0 |φ(x)| 0 〉=√^12 v , (84.3)
where we have made a global U(1) transformation to set the phase of the
VEV to zero, and
v= (4|m^2 |/λ)^1 /^2. (84.4)

We therefore write

φ(x) =√^12 (v+ρ(x))e−iχ(x)/v, (84.5)
whereρ(x) andχ(x) are real scalar fields. The scalar potential depends
only onρ, and is given by

V(φ) =^14 λv^2 ρ^2 +^14 λvρ^3 + 161 λρ^4. (84.6)
Sinceχdoes not appear in the potential, it is massless; it is the Goldstone
boson for the spontaneously broken U(1) symmetry.
The big difference in the gauge theory is that we can make a gauge
transformation that shifts the phase of φ(x) by an arbitrary spacetime
function. We can use this gauge freedom to setχ(x) = 0; this choice is
calledunitary gauge. Using eq. (84.5) withχ(x) = 0 in eq. (84.1), we have

−(Dμφ)†Dμφ=−^12 (∂μρ+ig(v+ρ)Aμ)(∂μρ−ig(v+ρ)Aμ)
=−^12 ∂μρ∂μρ−^12 g^2 (v+ρ)^2 AμAμ. (84.7)
Expanding out the last term, we see that the gauge field now hasa mass

M=gv. (84.8)
84: Spontaneous Breaking of Gauge Symmetries 513

This is theHiggs mechanism: the Goldstone boson disappears, and the
gauge field acquires a mass. Note that this leaves the counting of particle
spin states unchanged: a massless spin-one particle has twospin states,
but a massive one has three. The Goldstone boson has become the third
orlongitudinalstate of the now-massive gauge field. A scalar field whose
VEV breaks a gauge symmetry is generically called aHiggs field.
This generalizes in a straightforward way to a nonabelian gauge theory.
Consider a complex scalar fieldφin a representation R of the gauge group.
The kinetic term forφis−(Dμφ)†Dμφ, where the covariant derivative is
(Dμφ)i=∂μφi−igaAaμ(TRa)ijφj, and the indicesiandjrun from 1 tod(R).
We assume thatφacquires a VEV

〈 0 |φi(x)| 0 〉=√^12 vi, (84.9)
where the value ofviis determined (up to a global gauge transformation)
by minimizing the potential. If we replaceφby its VEV in−(Dμφ)†Dμφ,
we find a mass term for the gauge fields,

Lmass=−^12 (M^2 )abAaμAbμ, (84.10)
where the mass-squared matrix is

(M^2 )ab=^12 g^2 v∗i{TRa,TRb}ijvj. (84.11)
The anticommutator appears becauseAaμAbμis symmetric ona↔b, and
so we replacedTRaTRbwith^12 {TRa,TRb}.
If the fieldφis real rather than complex (which is possible only if R
is a real representation), then we remove the factor of root-two from the
right-hand side of eq. (84.9), but this is compensated by an extra factor of
one-half from the kinetic term for a real scalar field; thus eq. (84.11) holds
as written. If there is more than one gauge group, then theg^2 in eq. (84.11)
is replaced bygagb, wheregais the coupling constant that goes along with
the generatorTa, and all generators of all gauge groups are included in the
mass-squared matrix.
Recall from section 32 that a generatorTais spontaneously broken if
(TRa)ijvj 6 = 0. From eq. (84.11), we see that gauge fields corresponding
to broken generators get a mass, while those corresponding to unbroken
generators do not. The unbroken generators (if any) form a gauge group
with massless gauge fields. The massive gauge fields (and all other fields)
form representations of this unbroken group.
Let us work out some simple examples.
Consider the gauge group SU(N), with a complex scalar fieldφin the
fundamental representation. We can make a global SU(N) transforma-
tion to bring the VEV entirely into the last component, and furthermore

84: Spontaneous Breaking of Gauge Symmetries 514

make it real. Any generator (Ta)ijthat does not have a nonzero entry in
the last column will remain unbroken. These generators forman unbro-
ken SU(N−1) gauge group. There are three classes of broken generators:
those with (Ta)iN =^12 fori 6 =N (there areN−1 of these); those with
(Ta)iN=−^12 ifori 6 =N(there are alsoN−1 of these), and finally the sin-
gle generatorTN

(^2) − 1
= [2N(N−1)]−^1 /^2 diag(1,..., 1 ,−(N−1)). The gauge
fields corresponding to the generators in the first two classes get a mass
M=^12 gv; we can group them into a complex vector field that transformsin
the fundamental representation of the unbroken SU(N−1) subgroup. The
gauge field corresponding toTN
(^2) − 1
gets a massM= [(N−1)/ 2 N]^1 /^2 gv; it
is a singlet of SU(N−1).
Consider the gauge group SO(N), with a real scalar field in the fun-
damental representation. We can make a global SO(N) transformation to
bring the VEV entirely into the last component. Any generator (Ta)ijthat
does not have a nonzero entry in the last column will remain unbroken.
These generators form an unbroken SO(N−1) subgroup. There areN− 1
broken generators, those with (Ta)iN=−ifori 6 =N. The corresponding
gauge fields get a massM=gv; they form a fundamental representation
of the unbroken SO(N−1) subgroup. In the caseN= 3, this subgroup is
SO(2), which is equivalent to U(1).
Consider the gauge group SU(N), with a real scalar field Φa in the
adjoint representation. It will prove more convenient to work with the
matrix-valued field Φ = φaTa; the covariant derivative of Φ isDμΦ =
∂μΦ−igAaμ[Ta,Φ], and the VEV of φis a traceless hermitian N×N
matrixV. Thus the mass-squared matrix for the gauge fields is (M^2 )ab=
−^12 g^2 Tr{[Ta,V],[Tb,V]}. We can make a global SU(N) transformation to
bringVinto diagonal form. Suppose the diagonal entries consist ofN 1 v 1 ’s,
followed byN 2 v 2 ’s, etc., wherev 1 < v 2 < ..., and
∑
iNivi= 0. Then all
generators whose nonzero entries lie entirely within theithblock commute
withV, and hence form an unbroken SU(Ni) subgroup. Furthermore, the
linear combination of diagonal generators that is proportional to V also
commutes withV, and forms a U(1) subgroup. Thus the unbroken gauge
group is SU(N 1 )×SU(N 2 )×...×U(1). The gauge coupling constants for
the different groups are all the same, and equal to the original SU(N) gauge
coupling constant.
As a specific example, consider the case of SU(5), which has 24gener-
ators. Let the diagonal entries ofV be given by (−^13 ,−^13 ,−^13 ,+^12 ,+^12 )v.
The unbroken subgroup is then SU(3)×SU(2)×U(1). The number of
broken generators is 24− 8 − 3 −1 = 12. The generator of the U(1) sub-
group isT^24 = diag(−^13 c,−^13 c,−^13 c,+^12 c,+^12 c), wherec^2 = 3/5. Under the
unbroken SU(3)×SU(2)×U(1) subgroup, the 5 representation of SU(5)

84: Spontaneous Breaking of Gauge Symmetries 515

transforms as
5 →(3, 1 ,−^13 )⊕(1, 2 ,+^12 ). (84.12)

Here the last entry is the value ofT^24 /c. The5 of SU(5) then transforms
as
5 →( ̄ 3 , 1 ,+^13 )⊕(1, 2 ,−^12 ). (84.13)

To find out how the adjoint or 24 representation of SU(5) transforms under
the SU(3)×SU(2)×U(1) subgroup, we use the SU(5) relation

5 ⊗5 = 24⊕ 1. (84.14)
From eqs. (84.12) and (84.13), we have

5 ⊗ 5 →[(3, 1 ,−^13 )⊕(1, 2 ,+^12 )]⊗[( ̄ 3 , 1 ,+^13 )⊕(1, 2 ,−^12 )]. (84.15)
If we expand this out, and compare with eq. (84.14), we see that

24 →(8, 1 ,0)⊕(1, 3 ,0)⊕(1, 1 ,0)
⊕(3, 2 ,−^56 )⊕( ̄ 3 , 2 ,+^56 ). (84.16)
The first line on the right-hand side of eq. (84.16) is the adjoint repre-
sentation of SU(3)×SU(2)×U(1); the corresponding gauge fields remain
massless. The second line shows us that the gauge fields corresponding to
the twelve broken generators can be grouped into a complex vector field
in the representation (3, 2 ,−^56 ). Since it is an irreducible representation of
the unbroken subgroup, all twelve vectors fields must have the same mass.
This mass is most easily computed from (M^2 )^44 =−g^2 Tr([T^4 ,V][T^4 ,V]),
where we have defined (T^4 )ij=^12 (δi^1 δj 4 +δi^4 δj 1 ); the result isM= 6 √^52 gv.

Problems
84.1) Conside a theory with gauge group SU(N), with a real scalar field Φ
in the adjoint representation, and potential

V(Φ) =^12 m^2 Tr Φ^2 +^14 λ 1 Tr Φ^4 +^14 λ 2 (Tr Φ^2 )^2. (84.17)
This is the most general potential consistent with SU(N) symmetry
and a Z 2 symmetry Φ↔ −Φ, which we impose to keep things sim-
ple. We assume m^2 <0. We can work in a basis in which Φ =
vdiag(α 1 ,...,αN), with the constraints
∑
iαi= 0 and
∑
iα
2
i= 1.
a) ExtremizeV(Φ) with respect tov. Solve forv, and plug your result
back intoV(Φ). You should find
V(Φ) =
−^14 (m^2 )^2
λ 1 A(α) +λ 2 B(α)
, (84.18)
84: Spontaneous Breaking of Gauge Symmetries 516

whereA(α) andB(α) are functions ofαi.
b) Show thatλ 1 A(α) +λ 2 B(α) must be everywhere positive in order
for the potential to be bounded below.
c) Show that the absolute mimimum of the potential (assumingthat
it is bounded below) occurs at the absolute minimum ofλ 1 A(α) +
λ 2 B(α).
d) Show that, at any extremum of the potential, theαitake on at
most three different values, and that these three values sum to zero.
Hint: impose the constraints with Lagrange multipliers.
e) Show that, forλ 1 >0 andλ 2 >0, at the absolute minimum of
V(Φ) the unbroken symmetry group is SU(N+)×SU(N−)×U(1),
whereN+=N−=^12 NifNis even, andN±=^12 (N±1) ifNis odd.
85: Spontaneously Broken Abelian Gauge Theory 517

85 Spontaneously Broken Abelian Gauge Theory (61, 84)
Theory
Prerequisite: 61, 84
Consider scalar electrodynamics, specified by the lagrangian

L=−(Dμφ)†Dμφ−V(φ)−^14 FμνFμν, (85.1)
whereφis a complex scalar field andDμ=∂μ−igAμ. We choose

V(φ) =^14 λ(φ†φ−^12 v^2 )^2 , (85.2)
which yields a nonzero VEV forφ. We therefore write

φ(x) =√^12 (v+ρ(x))e−iχ(x)/v, (85.3)
whereρ(x) andχ(x) are real scalar fields. The scalar potential depends
only onρ, and is given by

V(φ) =^14 λv^2 ρ^2 +^14 λvρ^3 + 161 λρ^4. (85.4)
We can now make a gauge transformation to set
χ(x) = 0. (85.5)
This isunitary gauge. The kinetic term forφbecomes

−(Dμφ)†Dμφ=−^12 ∂μρ∂μρ−^12 g^2 (v+ρ)^2 AμAμ. (85.6)
We see that the gauge field has acquired a mass

M=gv. (85.7)
The terms inLthat are quadratic inAμare
L 0 =−^14 FμνFμν−^12 M^2 AμAμ. (85.8)
The equation of motion that follows from eq. (85.8) is

[(−∂^2 +M^2 )gμν+∂μ∂ν]Aν= 0. (85.9)
If we act with∂μon this equation, we get

M^2 ∂νAν= 0. (85.10)
85: Spontaneously Broken Abelian Gauge Theory 518

If we now use eq. (85.10) in eq. (85.9), we find that each component ofAν
obeys the Klein-Gordon equation,

(−∂^2 +M^2 )Aν= 0. (85.11)
The general solution of eqs. (85.9) and (85.10) is

Aμ(x) =
∑
λ=−, 0 ,+
∫
dk ̃
[
εμλ∗(k)aλ(k)eikx+εμλ(k)a†λ(k)e−ikx
]
, (85.12)
where the polarization vectors must satisfykμεμλ(k) = 0. In the rest frame,
wherek= (M, 0 , 0 ,0), we choose the polarization vectors to correspond to
definite spin along the ˆzaxis,

ε+(0) =√^12 (0, 1 ,−i,0),
ε−(0) =√^12 (0, 1 ,+i,0),
ε 0 (0) = (0, 0 , 0 ,1). (85.13)
More generally, the three polarization vectors along with the timelike unit
vectorkμ/M form an orthonormal and complete set,

k·εμλ(k) = 0, (85.14)
ελ′(k)·ε∗λ(k) =δλ′λ, (85.15)
∑
λ=−, 0 ,+
εμλ∗(k)ενλ(k) =gμν+
kμkν
M^2
. (85.16)
Since the lagrangian of eq. (85.8) has no manifest gauge invariance,
quantization is straightforward. The coefficientsa†λ(k) andaλ(k) become
particle creation and annihilation operators in the usual way, and the prop-
agator of theAμfield is given by

i〈 0 |TAμ(x)Aν(y)| 0 〉=
∫
d^4 k
(2π)^4
eik(x−y)
k^2 +M^2 −iǫ
∑
λε
μ∗
λ(k)ε
ν
λ(k)
=
∫
d^4 k
(2π)^4
eik(x−y)
k^2 +M^2 −iǫ
(
gμν+
kμkν
M^2
)
. (85.17)

The interactions of the massive vector fieldAμwith the real scalar fieldρ
can be read off of eq. (85.6). The self-interactions of theρfield can be read
off of eq. (85.4). The resulting Feynman rules can be used for tree-level
calculations.
Loop calculations are more subtle. We have imposed the gaugecondi-
tionχ(x) = 0, which corresponds to inserting a functional delta function

85: Spontaneously Broken Abelian Gauge Theory 519

∏
xδ(χ(x)) into the path integral. In order to integrate overχ, we must
make a change of integration variables from Reφand Imφtoρandχ; this
is simply a transformation from cartesian to polar coordinates, analogous
todxdy=rdr dφ. So we must include a factor analogous torin the
functional measure; this factor is

∏
x
(
v+ρ(x)
)
= det(v+ρ)
∝det(1 +v−^1 ρ)
∝
∫
D ̄cDc e−im
(^2) gh∫d (^4) x ̄c(1+v− (^1) ρ)c

. (85.18)

In the last line, we have written the functional determinantas an integral
over ghost fields. We see that they have no kinetic term, and wehave
chosen the overall nomalization of their action so that their mass ismgh,
wheremgh is an arbitrary mass parameter. Thus the momentum-space
propagator for the ghosts is simply∆( ̃ k^2 ) = 1/m^2 gh. We also see that there
is a ghost-ghost-scalar vertex, with vertex factor−im^2 ghv−^1 , but there is no
interaction between the ghosts and the vector field.
This seems like a fairly convenient gauge for loop calculations, but there
is a complication. The fact that the ghost propagator is independent of the
momentum means that additional internal ghost propagatorsdo not help
the convergence of loop-momentum integrals. The same is true of vector-
field propagators; from eq. (85.17) we see that, in momentum space, the
propagator scales like 1/M^2 in the limit that all components ofkbecome
large. Thus, in unitary gauge, loop diagrams with arbitrarily many external
lines diverge. This makes it difficult to establish renormalizability.
A gauge that does not suffer from this problem is a generalization of
Rξgauge (and in fact this name has traditionally been applied only to this
generalization). We begin by using a cartesian basis forφ,

φ=√^12 (v+h+ib), (85.19)
wherehandbare real scalar fields. In terms ofhandb, the potential is

V(φ) =^14 λv^2 h^2 +^14 λvh(h^2 +b^2 ) + 161 λ(h^2 +b^2 )^2 , (85.20)
and the covariant derivative ofφis

Dμφ=√^12
[
(∂μh+gbAμ) +i(∂μb−g(v+h)Aμ)
]
. (85.21)

Thus the kinetic term forφbecomes

−(Dμφ)†Dμφ=−^12 (∂μh+gbAμ)^2 −^12 (∂μb−g(v+h)Aμ)^2. (85.22)
85: Spontaneously Broken Abelian Gauge Theory 520

Expanding this out, and rearranging, we get

−(Dμφ)†Dμφ=−^12 ∂μh∂μh−^12 ∂μb∂μb−^12 g^2 v^2 AμAμ+gvAμ∂μb
+gAμ(h∂μb−b∂μh)
−gvhAμAμ−^12 g^2 (h^2 +b^2 )AμAμ. (85.23)
The first line on the right-hand side of eq. (85.23) contains all the terms
that are quadratic in the fields. The first two are the kinetic terms for the
handbfields. The third is the mass term for the vector field. The fourth
is an annoying cross term between the vector field and the derivative ofb.
In abelian gauge theory, in the absence of spontaneous symmetry break-
ing, we fixRξgauge by adding toLthe gauge-fixing and ghost terms

Lgf+Lgh=−^12 ξ−^1 G^2 − ̄c
δG
δθ
c , (85.24)
whereG=∂μAμ, andθ(x) parameterizes an infinitesimal gauge transfor-
mation,

Aμ→Aμ−∂μθ , (85.25)
φ→φ−igθφ. (85.26)
WithG=∂μAμ, we haveδG/δθ=−∂^2. Thus the ghost fields have no
interactions, and can be ignored.
In the presence of spontaneous symmetry breaking, we chooseinstead

G=∂μAμ−ξgvb , (85.27)
which reduces to∂μAμwhenv= 0. Multiplying outG^2 , we have

Lgf=−^12 ξ−^1 ∂μAμ∂νAν+gvb∂μAμ−^12 ξg^2 v^2 b^2
=−^12 ξ−^1 ∂μAν∂νAμ−gvAμ∂μb−^12 ξg^2 v^2 b^2 , (85.28)
where we integrated by parts in the first two terms to get the second line.
Note that the second term on the second line of eq. (85.28) cancels the
annoying last term on the first line of eq. (85.23). Also, the last term on
the second line of eq. (85.28) gives a massξ^1 /^2 Mto thebfield.
We must still evaluateLgh. To do so, we first translate eq. (85.26) into

h→h+gθb , (85.29)
b→b−gθ(v+h). (85.30)
Then we have
δG
δθ
=−∂^2 +ξg^2 v(v+h). (85.31)

85: Spontaneously Broken Abelian Gauge Theory 521

From eq. (85.24) we see that the ghost lagrangian is

Lgh=− ̄c
[
−∂^2 +ξg^2 v(v+h)
]
c
=−∂μ ̄c∂μc−ξg^2 v^2 ̄cc−ξg^2 vh ̄cc. (85.32)
We see from the second term that the ghost has acquired the same mass
as thebfield,ξ^1 /^2 M.
Now let us examine the vector field. IncludingLgf, the terms inLthat
are quadratic in the vector field can be written as

L 0 =−^12 Aμ
[
gμν(−∂^2 +M^2 ) + (1−ξ−^1 )∂μ∂ν
]
Aν. (85.33)
In momentum space, this reads

L ̃ 0 =−^1
2
A ̃μ(−k)
[
(k^2 +M^2 )gμν+ (1−ξ−^1 )kμkν
]
A ̃ν(k). (85.34)
The kinematic matrix is
[
...

]
= (k^2 +M^2 )gμν+ (1−ξ−^1 )kμkν
= (k^2 +M^2 )
(
Pμν(k) +kμkν/k^2
)
+ (1−ξ−^1 )kμkν
= (k^2 +M^2 )Pμν(k) +ξ−^1 (k^2 +ξM^2 )kμkν/k^2 , (85.35)
where Pμν(k) = gμν −kμkν/k^2 projects onto the transverse subspace;
Pμν(k) andkμkν/k^2 are orthogonal projection matrices. Using this fact,
it is easy to invert eq. (85.35) to get the propagator for the massive vector
field inRξgauge,

∆ ̃μν(k) = P
μν(k)
k^2 +M^2 −iǫ
+
ξ kμkν/k^2
k^2 +ξM^2 −iǫ
. (85.36)
We see that the transverse components of the vector field propagate with
massM, while the longitudinal component propagates with the samemass
as theband ghost fields,ξ^1 /^2 M.
Eq. (85.36) simplifies greatly if we chooseξ= 1; then we have

∆ ̃μν(k) = g
μν
k^2 +M^2 −iǫ
(ξ= 1). (85.37)
On the other hand, leavingξas a free parameter allows us to check that all
ξdependence cancels out of any physical scattering amplitude. Since their
masses depend onξ, the ghosts, thebfield, and the longitudinal component
of the vector field must all represent unphysical particles that do not appear
in incoming or outgoing states.

85: Spontaneously Broken Abelian Gauge Theory 522

To summarize, inRξ gauge we have the physicalhfield with mass-
squaredm^2 h=^12 λv^2 and propagator 1/(k^2 +m^2 h), the unphysicalbfield
with propagator 1/(k^2 +ξM^2 ), the ghost fields ̄candcwith propagator
1 /(k^2 +ξM^2 ), and the vector field with the propagator of eq. (85.36). For
external vectors, the polarizations are still given by eq. (85.13), and obey
the sum rules of eq. (85.16). The mass parameterMis given byM=gv.
The interactions of these fields are governed by

L 1 =−^14 λvh(h^2 +b^2 )− 161 λ(h^2 +b^2 )^2
+gAμ(h∂μb−b∂μh)−gvhAμAμ−^12 g^2 (h^2 +b^2 )AμAμ
−ξg^2 vh ̄cc. (85.38)
It is interesting to consider the limitξ→ ∞. In this limit, the vector
propagator inRξgauge, eq. (85.36), turns into the massive vector propa-
gator of eq. (85.17),

∆ ̃μν(k) =g
μν+kμkν/M 2
k^2 +M^2 −iǫ
(ξ=∞). (85.39)
Thebfield becomes infinitely heavy, and we can drop it. (Equivalently,
its propagator goes to zero.) The ghost fields also become infinitely heavy,
but we must be more careful with them because their interaction term, the
last line of eq. (85.38), also contains a factor ofξ. The vertex factor for this
interaction is−iξg^2 v=−i(ξM^2 )v−^1. Note that this is the same vertex
factor that we found in unitary gauge for the ineraction between theρfield
and the ghost fields; see eq. (85.18) and takem^2 gh=ξM^2. Thus we cannot
drop the ghost fields, but we can take their propagator to be 1/m^2 ghrather
than 1/(k^2 +m^2 gh), sincek^2 ≪m^2 gh=ξM^2 in the limitξ→ ∞. This is
the ghost propagator that we found in unitary gauge. We conclude that
Rξgauge in the limitξ→∞is equivalent to unitary gauge. Of course, in
this limit, we reencounter the problems with divergent diagrams that led us
to consider alternative gauge choices in the first place. Forpractical loop
calculations,Rξgauge withξ= 1 is typically the most convenient.
In the next section, we considerRξgauge for nonabelian theories.

86: Spontaneously Broken Nonabelian Gauge Theory 523

86 Spontaneously Broken Nonabelian Gauge Theory (85)
Theory
Prerequisite: 85
In the previous section, we worked out the lagrangian for a U(1) gauge
theory with spontaneous symmetry breaking inRξgauge. In this section,
we extend this analysis to a general nonabelian gauge theory.
As in section 85, it will be convenient to work with real scalar fields.
We therefore decompose any complex scalar fields into pairs of real ones,
and organize all the real scalar fields into a big listφi,i= 1,...,N. These
real scalar fields form a (possibly reducible) representation R of the gauge
group. LetTabe the gauge-group generator matrices that act onφ; they
are linear combinations of the generators of the SO(N) group that rotates
all components ofφiinto each other. Because these SO(N) generators
are hermitian and antisymmetric, so are theTa’s. Thusi(Ta)ij is a real,
antisymmetric matrix.
The lagrangian for our theory can now be written as

L=−^12 DμφDμφ−V(φ)−^14 FaμνFμνa , (86.1)
where
(Dμφ)i=∂μφi−igaAaμ(Ta)ijφj (86.2)

is the covariant derivative, and the adjoint indexaruns over all generators
of all gauge groups. BecauseφiandAaμare real fields, andi(Ta)ijis a real
matrix, (Dμφ)iis real.
Now we suppose that the potentialV(φ) is minimized whenφhas a
VEV
〈 0 |φi(x)| 0 〉=vi. (86.3)

A generatorTais unbroken if (Ta)ijvj= 0, and broken if (Ta)ijvj 6 = 0.
Each broken generator results in a massless Goldstone boson. To see
this, we note that the potential must be invariant under a global gauge
transformation,
V((1−iθaTa)φ) =V(φ). (86.4)

Expanding to linear order in the infinitesimal parameterθ, we find

∂V
∂φj
(Ta)jkφk= 0. (86.5)
We differentiate eq. (86.5) with respect toφkto get

∂^2 V
∂φi∂φj
(Ta)jkφk+
∂V
∂φj
(Ta)jk= 0. (86.6)
86: Spontaneously Broken Nonabelian Gauge Theory 524

Now setφi=vi; then∂V/∂φivanishes, becauseφi=viminimizesV(φ).
Also, we can identify

(m^2 )ij=
∂^2 V
∂φi∂φj
∣∣
∣∣
∣φ
i=vi
(86.7)
as the mass-squared matrix for the scalars (after spontaneous symmetry
breaking). Thus eq. (86.6) becomes

(m^2 )ij(Tav)j= 0. (86.8)
We see that ifTav 6 = 0, thenTav is an eigenvector of the mass-squared
matrix with eigenvalue zero. So there is a zero eigenvalue for every linearly
independent broken generator.
Let us write
φi(x) =vi+χi(x), (86.9)

whereχiis a real scalar field. The covariant derivative ofφbecomes

(Dμφ)i=∂μχi−igaAaμ(Ta)ij(v+χ)j (86.10)
It is now convenient to define a set of real antisymmetric matrices

(τa)ij≡iga(Ta)ij, (86.11)
and the real rectangular matrix

Fai≡(τa)ijvj. (86.12)
We can now write

(Dμφ)i=∂μχi−Aaμ(Fa+τaχ)i. (86.13)
The kinetic term forφbecomes

−^12 DμφDμφ=−^12 ∂μχi∂μχi−^12 (FaiFbi)AaμAbμ+FaiAaμ∂μχi
+Aaμχi(τa)ij∂μχj−AaμAbμFai(τb)ijχj
−^12 AaμAbμχi(τaτb)ijχj. (86.14)
We see (from the second term on the right-hand side) that the mass-squared
matrix for the vector fields is

(M^2 )ab=FaiFbi= (FFT)ab. (86.15)
A theorem of linear algebra states that every real rectangular matrix can
be written as
Fai=Sab(Mbδbj)Rji, (86.16)

86: Spontaneously Broken Nonabelian Gauge Theory 525

whereSandRare orthogonal matrices, and the diagonal entriesMaare
real and nonnegative. From eq. (86.15) we see that these diagonal entries
are the masses of the vector fields. The vector fields of definite mass are
then given byA ̃aμ=SbaAbμ.
Now we are ready to fixRξgauge. To do so, we add toLthe gauge-
fixing and ghost terms

Lgf+Lgh=−^12 ξ−^1 GaGa− ̄ca
δGa
δθb
cb, (86.17)
where we choose
Ga=∂μAaμ−ξFaiχi. (86.18)

Then we have

Lgf=−^12 ξ−^1 ∂μAaμ∂νAaν+Faiχi∂μAaμ−^12 ξ(FaiFaj)χiχj
=−^12 ξ−^1 ∂μAaν∂νAaμ−FaiAaμ∂μχi−^12 ξ(FaiFaj)χiχj. (86.19)
We integrated by parts in the first two terms to get the second line. Note
that the second term on the second line of eq. (86.19) cancelsthe annoying
last term on the first line of eq. (86.14). Also, the last term on the second
line of eq. (86.19) makes a contribution to the mass-squaredmatrix for the
χfields,
ξ(M^2 )ij=ξFaiFaj=ξ(FTF)ij. (86.20)

Eq. (86.16) tells us that the eigenvalues of this matrix areξ^1 /^2 Ma, where
Maare the vector-boson masses. The mass-squared matrixξM^2 should
be added to the mass-squared matrixm^2 that we get from the potential,
eq. (86.7). Note that eqs. (86.8) and (86.12) imply that (m^2 )ijFaj = 0;
eq. (86.20) then yields (m^2 )ij(ξM^2 )jk= 0. Thus these two contributions to
the mass-squared matrix of the scalar fields live in orthogonal subspaces.
The scalar fields of definite mass are ̃χi=Rijχj, where the block ofRin the
m^2 subspace is chosen to diagonalizem^2. Them^2 subspace consists of the
physical, massive scalars, and theξM^2 subspace consists of the unphysical
Goldstone bosons; these are the fields that would be set to zero in unitary
gauge.
We must still evaluateLgh. To do so, we recall thatθa(x) parameterizes
an infinitesimal gauge transformation,

Aaμ→Aaμ−Dμabθb, (86.21)
χi→ −θa(τa)ij(v+χ)j. (86.22)
Thus we have

δGa
δθb
=−∂μDμab+ξFaj(τb)jk(v+χ)k
86: Spontaneously Broken Nonabelian Gauge Theory 526

=−∂μDμab+ξFajFbj+ξFaj(τb)jkχk
=−∂μDμab+ξ(M^2 )ab+ξFaj(τb)jkχk, (86.23)
and so the ghost lagrangian is

Lgh=−∂μc ̄aDμabcb−ξ(M^2 )abc ̄acb−ξFaj(τb)jkχk ̄cacb. (86.24)
The ghost fields of definite mass are ̃ca=Sbacband ̃ ̄ca=Sba ̄cb.
The complete gauge-fixed lagrangian is now given by eqs. (86.1), (86.14)
(86.19), and (86.24). We can rewrite it in terms of the fields of definite mass.
This results in the replacements

Fai→Maδai, (86.25)
(τa)ij→Sab(RTτbR)ij, (86.26)
fabc→SadSbeScgfdeg (86.27)
throughoutL. The Feynman rules then follow in the usual way.

Problems
86.1) Letφibe a complex scalar field in a complex representation R of the
gauge group. Under an infinitesimal gauge transformation, we have
δφi=−iθa(TRa)ijφj. Let us writeφi=√^12 (φi+iφi+d(R)), whereφiis a
real scalar field with the indexirunning from 1 to 2d(R). Then, under
an infinitesimal gauge transformation, we haveδφi=−iθa(Ta)ijφj.
a) ExpressTain terms of the real and imaginary parts ofTRa.
b) Show that theTamatrices satisfy the appropriate commutation
relations.

87: The Standard Model: Gauge and Higgs Sector 527

87 The Standard Model: Gauge and Higgs Sector (84)
Sector
Prerequisite: 84
We now turn to the construction of the Standard Model of elementary
particles, also called theGlashow–Weinberg–Salam model. This is the com-
plete (except for gravity) quantum field theory that appearsto describe our
world. It can be succinctly specified as a gauge theory with gauge group
SU(3)×SU(2)×U(1), with left-handed Weyl fields in three copies of the
representation (1, 2 ,−^12 )⊕(1, 1 ,+1)⊕(3, 2 ,+^16 )⊕( ̄ 3 , 1 ,−^23 )⊕( ̄ 3 , 1 ,+^13 ), and
a complex scalar field in the representation (1, 2 ,−^12 ). Here the last entry
of each triplet gives the value of the U(1) charge, known ashypercharge.
The lagrangian includes all terms of mass dimension four or less that are
allowed by the gauge symmetries and Lorentz invariance.
We will construct the Standard Model over several sections. We begin
with theelectroweakpart of the gauge group, SU(2)×U(1), and the complex
scalar fieldφ, known as theHiggs field, in the representation (2,−^12 ). The
Higgs field acquires a nonzero VEV that spontaneously breaksSU(2)×U(1)
to U(1); the unbroken U(1) is identified as electromagnetism.
We begin with the covariant derivative of the Higgs fieldφ,
(Dμφ)i=∂μφi−i[g 2 AaμTa+g 1 BμY]ijφj, (87.1)

whereTa =^12 σaandY =−^12 I;Y is the hypercharge generator. It will
prove useful to write outg 2 AaμTa+g 1 BμY in matrix form,

g 2 AaμTa+g 1 BμY =
1
2
(
g 2 A^3 μ−g 1 Bμ g 2 (A^1 μ−iA^2 μ)
g 2 (A^1 μ+iA^2 μ) −g 2 A^3 μ−g 1 Bμ
)
. (87.2)

Now suppose thatφhas a potential

V(φ) =^14 λ(φ†φ−^12 v^2 )^2. (87.3)
This potential givesφa nonzero VEV. We can make a global gauge trans-
formation to bring this VEV entirely into the first component, and further-
more make it real, so that

〈 0 |φ(x)| 0 〉=
1
√
2
(
v
0
)
. (87.4)

The kinetic term forφis−(Dμφ)†Dμφ. After replacingφby its VEV, we
find a mass term for the gauge fields,

Lmass=−^18 v^2 ( 1, 0 )
(
g 2 A^3 μ−g 1 Bμ g 2 (A^1 μ−iA^2 μ)
g 2 (A^1 μ+iA^2 μ) −g 2 A^3 μ−g 1 Bμ
) 2 (
1
0
)
. (87.5)

87: The Standard Model: Gauge and Higgs Sector 528

To diagonalize this mass-squared matrix, we first define theweak mixing
angle
θW≡tan−^1 (g 1 /g 2 ), (87.6)

and the fields

Wμ±≡√^12 (A^1 μ∓iA^2 μ), (87.7)
Zμ≡cWA^3 μ−sWBμ, (87.8)
Aμ≡sWA^3 μ+cWBμ, (87.9)
wheresW≡sinθW,cW≡cosθW. In terms of these fields, eq. (87.5) becomes

Lmass=−^18 g^22 v^2 ( 1, 0 )
( 1
cWZμ
√
2 Wμ+
√
2 Wμ− ...
)

1
0


=−(g 2 v/2)^2 W+μWμ−−^12 (g 2 v/ 2 cW)^2 ZμZμ
=−MW^2 W+μWμ−−^12 MZ^2 ZμZμ, (87.10)
where we have identified

MW=g 2 v/ 2 , (87.11)
MZ=MW/cosθW. (87.12)
The observed masses of theW±andZ^0 particles areMW= 80.4 GeV and
MZ= 91.2 GeV. Eq. (87.12) then implies cosθW= 0.882, or, as it is more
usually expressed, sin^2 θW= 0.223.^1
Note that theAμfield remains massless; this signifies that there is an
unbroken U(1) subgroup. We will identify this unbroken U(1)with the
gauge group of electromagnetism.
Before introducing leptons and quarks (which we do in sections 87 and
88), let us work out the complete lagrangian for the gauge andHiggs fields,
in unitary gauge. This is sufficient for tree-level calculations.
The two complex components of theφfield yield four real scalar fields;
three of these become the longitudinal components of theW±andZ^0. The

(^1) Of course, this number is only meaningful once a renormalization scheme has been
specified. We are implicitly using an on-shell scheme in whichθWisdefinedby the
relation cosθW=MW/MZ, whereMWandMZare the actual particle masses. The
relationg 1 =g 2 tanθWis then subject to loop corrections that depend on the precise
definitions adopted forg 1 andg 2. In theMS scheme, on the other hand,θWis defined
by eq. (87.6), and forμ=MZ, we have sin^2 θW= 0.231.

87: The Standard Model: Gauge and Higgs Sector 529

remaining scalar field must be able to account for shifts in the overall scale
ofφ. Thus we can write, in unitary gauge,

φ(x) =
1
√
2
(
v+H(x)
0
)
, (87.13)
whereHis a real scalar field; the corresponding particle is theHiggs boson.
The potential now reads

V(φ) =^14 λv^2 H^2 +^14 λvH^3 + 161 λH^4. (87.14)
We see that the mass of the Higgs boson is given bym^2 H=^12 λv^2. (As of
this writing, the Higgs boson has not been observed; the lower limit on its
mass ismH >115 GeV.) The kinetic term forH comes from the kinetic
term forφ, and is the usual one for a real scalar field,−^12 ∂μH∂μH. Finally,
recall that the mass term for the gauge fields, eq. (87.10), isproportional
tov^2. Hence it should be multiplied by a factor of (1 +v−^1 H)^2.
Now we have to work out the kinetic terms for the gauge fields. We
have
L=−^14 FaμνFμνa −^14 BμνBμν, (87.15)

where

Fμν^1 =∂μA^1 ν−∂νA^1 μ+g 2 (A^2 μA^3 ν−A^2 νA^3 μ), (87.16)
Fμν^2 =∂μA^2 ν−∂νA^2 μ+g 2 (A^3 μA^1 ν−A^3 νA^1 μ), (87.17)
Fμν^3 =∂μA^3 ν−∂νA^3 μ+g 2 (A^1 μA^2 ν−A^1 νA^2 μ), (87.18)
Bμν≡∂μBν−∂νBμ. (87.19)
Next, form the combinationsFμν^1 ±iFμν^2. Using eq. (87.7), we find

√^1
2 (F
1
μν−iF
2
μν) =DμW
+
ν −DνW
+
μ , (87.20)
√^1
2 (F
1
μν+iF
2
μν) =D
†
μW
−
ν −D
†
νW
−
μ , (87.21)
where we have defined a covariant derivative that acts onWμ+,

Dμ≡∂μ−ig 2 A^3 μ
=∂μ−ig 2 (sWAμ+cWZμ). (87.22)
If we identifyAμas the electromagnetic vector potential, and assign electric
chargeQ= +1 (in units of the proton charge) to theW+, then we see from

87: The Standard Model: Gauge and Higgs Sector 530

eq. (87.22) that we must identify the electromagnetic coupling constante
as
e=g 2 sinθW. (87.23)

Here we are adopting the convention thateis positive. (In our treatment
of quantum electrodynamics, we used the convention thateis negative, but
that is less convenient in the present context.)
We also have

Fμν^3 =∂μA^3 ν−∂νA^3 μ−ig 2 (Wμ+Wν−−Wν+Wμ−)
=sWFμν+cWZμν−ig 2 (Wμ+Wν−−Wν+Wμ−), (87.24)
Bμν=cWFμν−sWZμν, (87.25)
whereFμν=∂μAν−∂νAμis the usual electromagnetic field strength, and

Zμν≡∂μZν−∂νZμ (87.26)
is the abelian field strength associated with theZμfield.
Now we can assemble all of this into the complete lagrangian for the
electroweak gauge fields and the Higgs boson in unitary gauge. We will
expressg 2 in terms ofeandθWviag 2 =e/sinθW, andλin terms ofmH
andvviaλ= 2m^2 H/v^2. We ultimately get

L=−^14 FμνFμν−^14 ZμνZμν−D†μW−νDμWν++D†μW−νDνWμ+
+ie(Fμν+ cotθWZμν)Wμ+Wν−
−^12 (e^2 /sin^2 θW)(W+μWμ−W+νWν−−W+μWμ+W−νWν−)
−(MW^2 W+μWμ−+^12 MZ^2 ZμZμ)(1 +v−^1 H)^2
−^12 ∂μH∂μH−^12 m^2 HH^2 −^12 m^2 Hv−^1 H^3 −^18 m^2 Hv−^2 H^4 , (87.27)
where
Dμ=∂μ−ie(Aμ+ cotθWZμ). (87.28)

With theWμ+field assigned electric chargeQ= +1, this lagrangian exhibits
manifest electromagnetic gauge invariance. The full underlying SU(2)×
U(1) gauge invariance is not manifest, however, because we have fixed uni-
tary gauge.

Reference Notes
Discussions of the Standard Model inRξgauge can be found inCheng &
LiandRamond II.

Problems
87: The Standard Model: Gauge and Higgs Sector 531

87.1) Find the generatorQof the unbroken U(1) subroup as a linear com-
bination of theTa’s andY.

87.2) a) Ignoring loop corrections, find the numerical values ofv,g 1 , and
g 2. Takee^2 / 4 π=α(MZ) = 1/ 127 .9 and sin^2 θW= 0.231.
b) TheFermi constantis defined (at tree level) as

GF≡
e^2
4
√
2 sin^2 θWMW^2
. (87.29)
Find its numerical value in GeV−^2.
c) ExpressGFin terms ofv.
87.3) In this problem we will work out the generator matricesintroduced
in section 86 for the case of the Standard Model.
a) Write the Higgs field as

φ=
1
√
2
(
φ 1 +iφ 3
φ 2 +iφ 4
)
. (87.30)

whereφiis a real scalar field. Express the SU(2) generatorsTaand
the hypercharge generatorY as 4×4 matricesTaandYthat act on
φi. Hint: see problem 86.1.
b) Compute the matrixFai, defined in eq. (86.12).
c) Compute the mass-squared matrix for the vector fields, (M^2 )ab=
FaiFbi, and find its eigenvalues.
87.4) Work out the Feynman rules for the lagrangian of eq. (87.27).

87.5) Assume thatmH> 2 MZ, and compute (at tree level) the decay rate of
the Higgs boson intoW+W−andZ^0 Z^0 pairs. Express your answer
in GeV formH= 200 GeV.

88: The Standard Model: Lepton Sector 532

88 The Standard Model: Lepton Sector (75, 87)
Prerequisite: 75, 87
Leptons are spin-one-half particles that are singlets of the color group.
There are six different flavors of lepton; see Table 2. The six flavors are
naturally grouped into threefamiliesorgenerations: eandνe,μandνμ,
τandντ.
Let us begin by describing a single lepton family, the electron and its
neutrino. We introduce left-handed Weyl fieldsℓand ̄ein the representa-
tions (2,−^12 ) and (1,+1) of SU(2)×U(1). Here the bar over theein the
field ̄eispart of the name of the field, and does not denote any sort of
conjugation. The covariant derivatives of these fields are

(Dμℓ)i=∂μℓi−ig 2 Aaμ(Ta)ijℓj−ig 1 (−^12 )Bμℓi, (88.1)
Dμe ̄=∂μ ̄e−ig 1 (+1)Bμe , ̄ (88.2)
and their kinetic terms are

Lkin=iℓ†iσ ̄μ(Dμℓ)i+ie ̄† ̄σμDμ ̄e. (88.3)
The representation (2,−^12 )⊕(1,+1) for the left-handed Weyl fields is com-
plex; hence the gauge theory is chiral, and therefore parityviolating.
We cannot write down a mass term involvingℓand/or ̄ebecause there
is no gauge-group singlet contained in any of the products

(2,−^12 )⊗(2,−^12 ),
(2,−^12 )⊗(1,+1),
(1,+1)⊗(1,+1). (88.4)
However, we are able to write down a Yukawa coupling of the form

LYuk=−yεijφiℓje ̄+ h.c. , (88.5)
whereφis the Higgs field in the (2,−^12 ) representation that we introduced in
the last section, andyis the Yukawa coupling constant. A gauge-invariant
Yukawa coupling is possible because there is a singlet on theright-hand
side of
(2,−^12 )⊗(2,−^12 )⊗(1,+1) = (1,0)⊕(3,0). (88.6)

There are no other gauge-invariant terms involvingℓor ̄ethat have mass
dimension four or less. Hence there are no other terms that wecould add
toLwhile preserving renormalizability.
We add eqs. (88.3) and (88.5) to the lagrangian forφand the gauge
fields that we worked out in the last section. In unitary gauge, we replace

88: The Standard Model: Lepton Sector 533

name symbol mass Q
(MeV)
electron e 0.511 − 1
electron neutrino νe 0 0
muon μ 105.7 − 1
muon neutrino νμ 0 0
tau τ 1777 − 1
tau neutrino ντ 0 0
Table 2: The six flavors of lepton. Qis the electric charge in units of
the proton charge. Each charged flavor is represented by a Dirac field, each
neutral flavor by a Majorana field (or, equivalently, a left-haned Weyl field).
Neutrino masses are exactly zero in the Standard Model.

φ 1 with√^12 (v+H), whereHis the real scalar field representing the physical
Higgs boson, andφ 2 with zero. The Yukawa term becomes

LYuk=−√^12 y(v+H)(ℓ 2 e ̄+ h.c.). (88.7)
It is now convenient to assign new names to the SU(2) components ofℓ,

ℓ=
(
ν
e
)
. (88.8)

(We will rely on context to distinguish the fieldefrom the electromagnetic
coupling constante.) Then eq. (88.7) becomes

LYuk=−√^12 y(v+H)(ee ̄+ ̄e†e†)
=−√^12 y(v+H)EE (88.9)
where we have defined a Dirac field for the electron,

E ≡
(
e
̄e†
)
. (88.10)

We see that the electron has acquired a mass

me=
yv
√
2
. (88.11)
The neutrino has remained massless.

88: The Standard Model: Lepton Sector 534

We can describe the neutrino with a Majorana field
N ≡
(
ν
ν†
)
. (88.12)

However, it is often more convenient to work with

NL≡PLN=
(
ν
0
)
, (88.13)
wherePL=^12 (1−γ 5 ). We can think ofNLas a Dirac field; for example, the
neutrino kinetic termiν†σ ̄μ∂μνcan be written asiNL∂/NL.
Now we return to eqs. (88.1) and (88.2), and express the covariant
derivatives in the terms of theWμ±,Zμ, andAμfields. From our results in
section 87, we have

g 2 A^1 μT^1 +g 2 A^2 μT^2 =
g 2
√
2
(
0 Wμ+
Wμ− 0
)
(88.14)
and

g 2 A^3 μT^3 +g 1 BμY =seW(sWAμ+cWZμ)T^3 +ceW(cWAμ−sWZμ)Y
=e(Aμ+ cotθWZμ)T^3 +e(Aμ−tanθWZμ)Y
=e(T^3 +Y)Aμ+e(cotθWT^3 −tanθWY)Zμ.(88.15)
Since we identifyAμas the electromagnetic field andeas the electromag-
netic coupling constant (with the convention thateis positive), we identify

Q=T^3 +Y (88.16)
as the generator of electric charge. Then, since

T^3 ν= +^12 ν , T^3 e=−^12 e , T^3 ̄e= 0, (88.17)
Y ν=−^12 ν , Y e=−^12 e , Ye ̄= + ̄e , (88.18)
we see from eq. (88.16) that

Qν= 0, Qe=−e , Qe ̄= + ̄e. (88.19)
This is just the set of electric charge assignments that we expect for the
electron and the neutrino. Then (since the action ofQon the fields is more

88: The Standard Model: Lepton Sector 535

familiar than the action ofY) it is convenient to replaceY in eq. (88.15)
withQ−T^3. We find

g 2 A^3 μT^3 +g 1 BμY =eQAμ+e[(cotθW+ tanθW)T^3 −tanθWQ]Zμ
=eQAμ+sWecW(T^3 −s^2 WQ)Zμ. (88.20)
In terms of the four-component fields, we have

(g 2 A^3 μT^3 +g 1 BμY)E =
[
−eAμ+sWecW(−^12 PL+s^2 W)Zμ
]
E, (88.21)
(g 2 A^3 μT^3 +g 1 BμY)NL=sWecW(+^12 )ZμNL. (88.22)
Using eqs. (88.14) and (88.21–88.22) in eqs. (88.1–88.3), we find the coup-
ings of the gauge fields to the leptons,

Lint=√^12 g 2 Wμ+J−μ+√^12 g 2 Wμ−J+μ+sWecWZμJZμ+eAμJEMμ , (88.23)
where we have defined the currents

J+μ≡ELγμNL, (88.24)
J−μ≡NLγμEL, (88.25)
JZμ≡J 3 μ−s^2 WJEMμ , (88.26)
J 3 μ≡^12 NLγμNL−^12 ELγμEL, (88.27)
JEMμ ≡ −EγμE. (88.28)
In many cases, we are interested in scattering amplitudes for leptons
whose momenta are all well below theW±andZ^0 masses. In this case, we
can integrate theWμ±andZμfields out of the path integral, as discussed
in section 29. We get the leading term (in a double expansion in powers
of the gauge couplings and inverse powers ofMWandMZ) by ignoring the
kinetic energy and other interactions of theWμ±andZμfields, solving the
equations of motion for them that follow fromLmass+Lint, whereLintis
given by eq. (88.23) and

Lmass=−MW^2 W+μWμ−−^12 MZ^2 ZμZμ, (88.29)
and finally substituting the solutions back intoLmass+Lint. This is equiv-
alent to evaluating tree-level Feynman diagrams with a singleW±orZ^0
exchanged, with the propagatorgμν/MW^2 ,Z. The result is

Leff=
g 22
2 MW^2
J+μJμ−+
e^2
2 s^2 Wc^2 WMZ^2
JZμJZμ
=
e^2
2 s^2 WMW^2
(J+μJμ−+JZμJZμ)
= 2
√
2 GF(J+μJμ−+JZμJZμ). (88.30)
88: The Standard Model: Lepton Sector 536

e
νμ
p 1 p 1
p 3
p 2
νe
μ
Figure 88.1: Feynman diagram for muon decay. The wavy line isaW
propagator.

We usede=g 2 sinθWandMW=MZcosθWto get the second line, and we
defined theFermi constant

GF≡
e^2
4
√
2 sin^2 θWMW^2
(88.31)
in the third line. We can use Leff to compute the tree-level scattering
amplitude for processes likeνee−→νee−; we leave this to the problems.
Having worked out the interactions of a single lepton generation, we
now examine what happens when there is more than one of them. Let us
consider the fieldsℓiIand ̄eI, whereI= 1, 2 ,3 is a generation index. The
kinetic term for all these fields is

Lkin=iℓ†Ii ̄σμ(Dμ)ijℓjI+ie ̄†I ̄σμDμ ̄eI, (88.32)
where the repeated generation index is summed. The most general Yukawa
term we can write down now reads

LYuk=−εijφiℓjIyIJ ̄eJ+ h.c. , (88.33)
whereyIJis a complex 3×3 matrix, and the generation indices are summed.
We can make unitary transformations in generation space on the fields:
ℓI →LIJℓJ and ̄eI →E ̄IJe ̄J, whereL andE ̄ are independent unitary
matrices. The kinetic terms are unchanged, and the Yukawa matrixyis
replaced withLTyE ̄. We can chooseLandE ̄so thatLTyE ̄is diagonal with
positive real entriesyI. The charged leptonsEIthen have massesmeI =
yIv/

√
2, and the neutrinos remain massless. In the currents, eqs. (88.24–
88.28), we simply add a generation indexIto each field, and sum over
it.
Let us work out the details for one process of particular importance:
muon decay,μ−→e−νeνμ. Let the four-component fields beEfor the
electron,Mfor the muon,Nefor the electron neutrino, andNm for the
muon neutrino. Only thecharged currents Jμ±are relevant; theneutral

88: The Standard Model: Lepton Sector 537

currentJZμand the electromagnetic currentJEMμ do not contribute. Ignoring
theτterms in the charged currents, we have

J+μ=ELγμNeL+MLγμNmL, (88.34)
J−μ=NeLγμEL+NmLγμML. (88.35)
The relevant term in the effective interaction is

Leff= 2
√
2 GF(ELγμNeL)(NmLγμML). (88.36)
This can be simplified by means of a Fierz identity (see problem 36.3),

Leff=− 4
√
2 GF(MCPLNe)(EPRNmC). (88.37)
Assigning momenta as shown in fig. (88.1), and using the usualFeynman
rules for incoming and outgoing particles and antiparticles, the scattering
amplitude is

T =− 4
√
2 GF(uT 1 CPLv′ 2 )(u′ 3 PRCu′ 1 T)
=− 4
√
2 GF(v 1 PLv′ 2 )(u′ 3 PRv′ 1 ). (88.38)
Taking the complex conjugate, and usingPL=PR, we find

T∗=− 4
√
2 GF(v′ 2 PRv 1 )(v′ 1 PLu′ 3 ). (88.39)
Multiplying eqs. (88.38) and (88.39), summing over final spins and averag-
ing over the initial spin, we get

〈|T|^2 〉=^12 (4
√
2)^2 G^2 FTr[(−p/ 1 −mμ)PL(−p/′ 2 )PR]
×Tr[(−p/′ 3 +me)PR(−p/′ 1 )PL]. (88.40)
The traces are easily evaluated, with the result

〈|T|^2 〉= 64G^2 F(p 1 p′ 2 )(p′ 1 p′ 3 ). (88.41)
We get the decay rate Γ by multiplying〈|T|^2 〉bydLIPS 3 (p 1 ) and integrat-
ing overp′ 1 , 2 , 3. We worked out the result (in the limitme≪mμ) in problem
11.3,

Γ =
G^2 Fm^5 μ
192 π^3
. (88.42)
After including one-loop corrections from electromagnetism, and account-
ing for the nonzero electron mass, the measured muon decay rate is used
to determine the value ofGF, with the resultGF= 1. 166 × 10 −^5 GeV−^2.

88: The Standard Model: Lepton Sector 538

Reference Notes
Lepton phenomonology is covered in more detail in inCheng & Li,Georgi,
Peskin & Schroeder,Quigg, andRamond II.

Problems
88.1) Verify the claim made immediately after eq. (88.6).

88.2) Show that a neutrino always has negative helicity, andthat an an-
tineutrino always has positive helicity. Hint: see section75.

88.3) Show that the sum of eqs. (88.32) and (88.33), when rewritten in terms
of fields of definite mass, has a global symmetry U(1)×U(1)×U(1).
The corresponding charges are calledelectron number,muon number,
andtau number; the sum of the charges is thelepton number. List
the value of each charge for each Dirac fieldEIandNLI.

88.4) Compute〈|T|^2 〉for muon decay using eq. (88.36), without making the
Fierz transformation to eq. (88.37), and verify eq. (88.41).

88.5) a) Write down the term inLeffthat is relevant for andνμe−→νμe−.
Express your answer in the form

Leff=√^12 GFNγμ(1−γ 5 )NEγμ(CV−CAγ 5 )E, (88.43)
whereNis the muon neutrino field, and determine the values ofCV
andCA.
b) Repeat part (a) forνee−→νee−.
c) Compute〈|T|^2 〉as a function of the Mandelstam variables, the
electron mass, andCVandCA.
88.6) Compute the rates for the decay processesW+→e+νe,Z^0 →e+e−,
andZ^0 →νeνe. Neglect the electron mass. Express your results in
GeV.

88.7)Anomalous dimension of the Fermi constant. The coefficient of the
effective interaction for muon decay, eq. (88.36), is subject to renor-
malization by quantum electrodynamic processes. In particular, we
can compute its anomalous dimensionγG, defined via

μ
d
dμ
GF(μ) =γG(α)GF(μ), (88.44)
whereα=e^2 / 4 πis the fine-structure constant in theMS scheme with
renormalization scaleμ.
88: The Standard Model: Lepton Sector 539

a) Argue that it isGF(MW) that is given by eq. (88.31).
b) Multiply eq. (88.36) by a renormalzing factorZG, and define
ln(ZG/Z 2 ) =
∑∞
n=1
Gn(α)
εn
, (88.45)
whereZ 2 is the renormalizing factor for a field of unit charge in spinor
electrodynamics. Show that
γG(α) =αG 1 ′(α). (88.46)
c) IfγG(α) =c 1 α+O(α^2 ) andβ(α) =b 1 α^2 +O(α^3 ), show that
GF(μ) =
[
α(μ)
α(MW)
]c 1 /b 1
GF(MW) (88.47)
forμ < MW. (For μ > MW, we should not be using an effective
interaction.)
d) Ifα(μ) ln(MW/μ)≪1, show that eq. (88.47) becomes
GF(μ) =
[
1 −c 1 α(μ) ln(MW/μ)
]
GF(MW). (88.48)
e) Use a Fierz identity to rewrite eq. (88.36) incharge retention form,
Leff= 2
√
2 ZGGF(ELγμML)(NmLγμNeL). (88.49)
f) Consider the process of muon decay with an extra photon con-
necting theμandelines. Work in Lorenz gauge, and with the four-
fermion vertex provided by eq. (88.49). Use your results from problem
62.2 to show that, in this gauge, there is noO(α) contribution toZG
in theMS scheme.
g) Use your result from part (d), and your result forZ 2 in Lorenz
gauge from problem 62.2, to show that c 1 = 0, and hence that
GF(μ) =GF(MW) at the one-loop level.
89: The Standard Model: Quark Sector 540

89 The Standard Model: Quark Sector (88)
Prerequisite: 88
Quarksare spin-one-half particles that are triplets of the color group. There
are six different flavors of quark; see Table 1 in section 83. The six flavors
are naturally grouped into threefamiliesorgenerations:uandd,cands,
tandb.
Let us begin by describing a single quark family, the up and down
quarks. We introduce left-handed Weyl fieldsq, ̄u, andd ̄in the represen-
tations (3, 2 ,+^16 ), ( ̄ 3 , 1 ,−^23 ), and ( ̄ 3 , 1 ,+^13 ) of SU(3)×SU(2)×U(1). Here
the bar over the letter in the fields ̄uandd ̄ispart of the name of the field,
and does not denoteany sortof conjugation. The covariant derivatives of
these fields are

(Dμq)αi=∂μqαi−ig 3 Aaμ(T 3 a)αβqβi−ig 2 Aaμ(T 2 a)ijqβj
−ig 1 (+^16 )Bμqαi, (89.1)
(Dμu ̄)α=∂μu ̄α−ig 3 Aaμ(T ̄ 3 a)αβu ̄β−ig 1 (−^23 )Bμu ̄α, (89.2)
(Dμd ̄)α=∂μd ̄α−ig 3 Aaμ(T 3 a)αβd ̄β−ig 1 (+^13 )Bμd ̄α. (89.3)
We rely on context to distinguish the SU(3) gauge fields from the SU(2)
gauge fields. The kinetic terms forq, ̄u, andd ̄are

Lkin=iq†αiσ ̄μ(Dμq)αi+i ̄u†α ̄σμ(Dμu ̄)α+id ̄†ασ ̄μ(Dμd ̄)α. (89.4)
The representation (3, 2 ,+^16 )⊕( ̄ 3 , 1 ,−^23 )⊕( ̄ 3 , 1 ,+^13 ) for the left-handed
Weyl fields is complex; hence the gauge theory is chiral, and therefore
parity violating.
We cannot write down a mass term involvingq, ̄u, and/ord ̄because
there is no gauge-group singlet contained in any of the products of their
representations. But we are able to write down Yukawa couplings of the
form
LYuk=−y′εijφiqαjd ̄α−y′′φ†iqαiu ̄α+ h.c. , (89.5)

whereφis the Higgs field in the (1, 2 ,−^12 ) representation that we introduced
in section 87, andy′andy′′are the Yukawa coupling constants. These
gauge-invariant Yukawa couplings are possible because there are singlets
on the right-hand sides of

(1, 2 ,−^12 )⊗(3, 2 ,+^16 )⊗( ̄ 3 , 1 ,+^13 ) = (1, 1 ,0)⊕... , (89.6)
(1, 2 ,+^12 )⊗(3, 2 ,+^16 )⊗( ̄ 3 , 1 ,−^23 ) = (1, 1 ,0)⊕.... (89.7)
89: The Standard Model: Quark Sector 541

There are no other gauge-invariant terms involvingq, ̄u, ord ̄that have
mass dimension four or less. Hence there are no other terms that we could
add toLwhile preserving renormalizability.
In unitary gauge, we replaceφ 1 with √^12 (v+H), whereHis the real
scalar field representing the physical Higgs boson, andφ 2 with zero. The
Yukawa term becomes

LYuk=−√^12 y′(v+H)qα 2 d ̄α−√^12 y′′(v+H)qα 1 u ̄α+ h.c.. (89.8)
It is now convenient to assign new names to the SU(2) components ofq,

q=
(
u
d
)
. (89.9)

Then eq. (89.8) becomes

LYuk=−√^12 y′(v+H)(dαd ̄α+d ̄†αd†α)−√^12 y′′(v+H)(uαu ̄α+ ̄u†αu†α)
=−√^12 y′(v+H)DαDα−√^12 y′′(v+H)UαUα, (89.10)
where we have defined Dirac fields for the down and up quarks,

Dα≡
(
dα
d ̄α†
)
, Uα≡
(
uα
u ̄†α
)
. (89.11)

We see from eq. (89.10) that the up and down quarks have acquired masses

md=
y′v
√
2
, mu=
y′′v
√
2
. (89.12)
Now we return to eqs. (89.1–89.3), and express the covariantderivatives
in the terms of theWμ±,Zμ, andAμfields. From our results in section 88,
we have

g 2 A^1 μT^1 +g 2 A^2 μT^2 =
√g^2
2
(
0 Wμ+
Wμ− 0
)
, (89.13)
g 2 A^3 μT^3 +g 1 BμY =eQAμ+sWecW(T^3 −s^2 WQ)Zμ, (89.14)
where
Q=T^3 +Y (89.15)

is the generator of electric charge. Then, since

T^3 u= +^12 u , T^3 d=−^12 d , T^3 u ̄= 0, T^3 d ̄= 0, (89.16)
Y u= +^16 u , Y d= +^16 d , Yu ̄=−^23 u , Y ̄ d ̄= +^13 d , ̄ (89.17)
we see from eq. (89.15) that

89: The Standard Model: Quark Sector 542

Qu= +^23 u Qd=−^13 d , Qu ̄=−^23 u , Q ̄ d ̄= +^13 d. ̄ (89.18)
This is just the set of electric charge assignments that we expect for the up
and down quarks. In terms of the four-component fields, we have

(g 2 A^3 μT^3 +g 1 BμY)U=
[
+^23 eAμ+sWecW(+^12 PL−^23 s^2 W)Zμ
]
U, (89.19)
(g 2 A^3 μT^3 +g 1 BμY)D=
[
−^13 eAμ+sWecW(−^12 PL+^13 s^2 W)Zμ
]
D, (89.20)
Using eqs. (89.13) and (89.19–89.20) in eqs. (89.1–89.4), we find the coup-
ings of the electroweak gauge fields to the quarks,

Lint=√^12 g 2 Wμ+J−μ+√^12 g 2 Wμ−J+μ+sWecWZμJZμ+eAμJEMμ , (89.21)
where we have defined the currents

J+μ≡DLγμUL, (89.22)
J−μ≡ULγμDL, (89.23)
JZμ≡J 3 μ−s^2 WJEMμ , (89.24)
J 3 μ≡^12 ULγμUL−^12 DLγμDL, (89.25)
JEMμ ≡+^23 UγμU −^13 DγμD. (89.26)
Having worked out the interactions of a single quark generation, we
now examine what happens when there is more than one of them. Let us
consider the fieldsqαiI, ̄uI, andd ̄I, whereI= 1, 2 ,3 is a generation index.
The kinetic term for all these fields is

Lkin=iq†αiI ̄σμ(Dμ)αiβjqβjI+i ̄u†αI ̄σμ(Dμ)αβu ̄βI+id ̄†αI ̄σμ(Dμ)αβd ̄βI ,
(89.27)
where the repeated generation index is summed. The most general Yukawa
term we can write down now reads

LYuk=−εijφiqαjIyIJ′ d ̄αJ−φ†iqαiIy′′IJ ̄uαJ+ h.c. , (89.28)
whereyIJ′ andyIJ′′ are complex 3×3 matrices, and the generation indices
are summed. In unitary gauge, this becomes

LYuk=−√^12 (v+H)dαIy′IJd ̄αJ−√^12 (v+H)uαIy′′IJ ̄uαJ+ h.c.. (89.29)
We can make unitary transformations in generation space on the fields:
dI→DIJdJ,d ̄I→D ̄IJd ̄J,uI→UIJuJ, and ̄uI →U ̄IJu ̄J, whereU,D,U ̄
andD ̄are independent unitary matrices. The kinetic terms are unchanged

89: The Standard Model: Quark Sector 543

(except for the couplings to theW±, as we will discuss momentarily), and
the Yukawa matricesy′andy′′are replaced withDTy′D ̄andUTy′′U ̄. We
can chooseD,D ̄,U, andU ̄so thatDTy′D ̄ andUTy′′U ̄ are diagonal with
positive real entriesyI′ andyI′′. The down quarksDI then have masses
mdI =y′Iv/

√
2, and the up quarks UI have massesmuI =yI′′v/
√
In
the neutral currentsJ 3 μandJEMμ , we simply add a generation indexIto
each field, and sum over it. The charged currents are more complicated,
however; they become
J+μ=DLI(V†)IJγμULJ, (89.30)
J−μ=ULIVIJγμDLK, (89.31)
whereV≡U†Dis theCabibbo–Kobayashi–Maskawa matrix(orCKM ma-
trixfor short). Note that we did not have this complication in thelepton
sector, because there we had only one Yukawa term.
A 3×3 unitary matrix has 9 real parameters. However, we are stillfree
to make the independent phase rotationsDI→eiαIDIandUI→eiβIUI,
as these leave the kinetic and mass terms invariant. These phase changes
allow us to make the first row and column ofVIJreal, eliminating 5 of the
9 parameters. The remaining four can be chosen asθ 1 (theCabibbo angle),
θ 2 ,θ 3 , andδ, where

V =



c 1 +s 1 c 3 +s 1 s 3
−s 1 c 2 c 1 c 2 c 3 −s 2 s 3 eiδ c 1 c 2 s 3 +s 2 c 3 eiδ
−s 1 s 2 c 1 s 2 c 3 +c 2 s 3 eiδ c 1 s 2 s 3 −c 2 c 3 eiδ


, (89.32)
andci= cosθiandsi= sinθi. The measured values of these angles are
s 1 = 0.224,s 2 = 0.041,s 3 = 0.016, andδ= 40◦. Note that the charged
currents now have some terms with a phase factoreiδ, and some without.
Since the time-reversal operatorTis antiunitary (T−^1 iT=−i), the charged
currents do not transform in a simple way under time reversal. This implies
that the charged current terms inLintare is not time-reversal invariant;
hence the electroweak interactions violate time-reversalsymmetry. Since
CPTis always a good symmetry, time-reversal violation is equivalent to
CPviolation;δis therefore sometimes called theCPviolating phase.
At high energies, we can use our results to compute electroweak con-
tributions to scattering amplitudes involving quarks. This is because, at
high energies, the SU(3) coupling g 3 is weak; we can, for example, re-
liably compute the decay rates of theW±andZ^0 into quarks, because
α 3 (MZ)≡g^23 (MZ)/ 4 π= 0.12 is small enough to make QCD loop correc-
tions a few-percent effect.

89: The Standard Model: Quark Sector 544

To understand low-energy processes such as neutron decay, we must first
write the currents in terms of hadron fields. We take this up inthe next
section. For now, we simply note that the terms in the chargedcurrents
that involve only up and down quarks are

J+μ=c 1 DLγμUL, (89.33)
J−μ=c 1 ULγμDL, (89.34)
wherec 1 is the cosine of the Cabibbo angle.

Reference Notes
Electroweak interactions of quarks are discussed in more detail inCheng &
Li,Georgi,Peskin & Schroeder,Quigg, andRamond II.

Problems
89.1) Verify the claims made immediately after eqs. (89.4) and (89.7).

89.2) Compute the rates for the decay processesW+→ ud ̄,Z^0 → ̄uu,
andZ^0 →dd ̄. Neglect the quark masses. Express your results in
GeV. Combine your answers with those of problem 88.6, and sum
over generations to get the total decay rates for theW±andZ^0. You
can neglect the masses of all quarks and leptons except the top quark,
and takeθ 2 =θ 3 = 0.

89.3) Show that the Standard Model is anomaly free. Hint: you must
consider 3–3–3, 2–2–2, 3–3–1, 2–2–1, and 1–1–1 anomalies, where the
number denotes the gauge group of one of the external gauge fields
in the triangle diagram. Why do we not need to worry about the
unlisted combinations?

89.4) Compute the leading term in the beta function for each of the three
gauge couplings of the Standard Model.

89.5) After integrating out theW±fields, we get an effective interaction
between the hadron and lepton currents that includes

Leff= 2
√
2 ZCC(ELγμNeL)(ULγμDL), (89.35)
where we have definedC≡c 1 GFat a renormalization scaleμ=MW,
andZC is a renormalizing factor. This interaction contributes to
neutron decay; see section 90. In this problem, following the analysis
of problem 88.7, we will compute the anomalous dimensionγCofC
due to one-loop photon and gluon exchange.
89: The Standard Model: Quark Sector 545

a) Use Fierz identities to show that eq. (89.35) can be rewritten as
Leff= 2
√
2 ZCC(ELγμDL)(ULγμNeL), (89.36)
and also as
Leff=− 4
√
2 ZCC(DCPLNe)(EPRUC). (89.37)
b) Working in Lorenz gauge and using the results of problem 88.7,
show that gluon exchange does not make a one-loop contribution to
ZC.
c) Show that only a photon connecting theeandulines makes a
one-loop contribution toZC.
d) Note thatEPRUC =e†u†, and compare this withEE =e†e ̄†+
h.c.. Argue that the photon-exchange contribution toZCis given by
the one-loop contribution toZmin spinor electrodynamics in Lorenz
gauge, with the replacement (−1)(+1)e^2 →(−1)(+^23 )e^2.
e) LetγC(α) =c 1 α+..., whereα=e^2 / 4 π, and findc 1. (Thisc 1
should not be confused with the cosine of the Cabibbo angle.)
90: Electroweak Interactions of Hadrons 546

90 Electroweak Interactions of Hadrons (83, 89)
Prerequisite: 83, 89
Now that we know how quarks couple to the electroweak gauge fields, we
can use this information to obtain amplitudes for various processes in-
volving hadrons. We will focus on three of the most important: neutron
decay,n→pe−ν ̄; charged pion decay,π−→μ−ν ̄μ; and neutral pion decay,
π^0 →γγ.
Recall from section 83 the chiral lagrangian for pions and nucleons,

L=−^14 fπ^2 Tr∂μU†∂μU+v^3 Tr(MU+M†U†)
+iN∂N/ −mNN(U†PL+UPR)N
−^12 (gA−1)iNγμ(U∂μU†PL+U†∂μUPR)N , (90.1)
whereU(x) = exp[2iπa(x)Ta/fπ],πais the pion field,Nis the nucleon field,
fπis the pion decay constant,Mis the quark mass matrix,v^3 is the value
of the quark condensate,mNis the nucleon mass, andgAis the axial vector
coupling. The electroweak gauge group SU(2)×U(1) is a subgroup of the
SU(2)L×SU(2)R×U(1)Vflavor group that we have in the limit of zero
quark mass. It will prove convenient to go through the formalprocedure
of gauging the full flavor group, and only later identifying the electroweak
subgroup. We therefore define matrix-valued gauge fieldslμ(x) andrμ(x)
that transform as

lμ→LlμL†+iL∂μL†, (90.2)
rμ→RrμR†+iR∂μR†. (90.3)
HereL(x) andR(x) are 2×2 unitary matrices that correspond to a general
SU(2)L×SU(2)R×U(1)Vgauge transformation; we restrict the U(1) part
of the transformation to the vector subgroup by requiring detL= detR
and Trlμ= Trrμ. The transformation rules for the pion and nucleon fields
are

U →LUR†, (90.4)
NL→LNL, (90.5)
NR→RNR, (90.6)
whereNL≡PLN andNR≡PRNare the left- and right-handed parts of
the nucleon field.
We can make the chiral lagrangian gauge invariant (except for terms
involving the quark masses) by replacing ordinary derivatives with appro-
priate covariant derivatives. We determine the covariant derivative of each

90: Electroweak Interactions of Hadrons 547

field by requiring it to transform in the same way as the field itself; for
example,DμU→L(DμU)R†. We thus find

DμU =∂μU−ilμU+iUrμ, (90.7)
DμU†=∂μU†+iU†lμ−irμU†, (90.8)
DμNL= (∂μ−ilμ)NL, (90.9)
DμNR= (∂μ−irμ)NR. (90.10)
Making the substitution∂→DinL, we learn how the pions and nucleons
couple to these gauge fields.
As in section 83, it is more convenient to work with the nucleon field
N, defined via
N= (uPL+u†PR)N, (90.11)

whereu^2 =U. Making this transformation, we ultimately find

L=−^14 fπ^2 Tr(∂μU†∂μU−ilμU
↔
∂μU†−irμU†
↔
∂μU
+lμlμ+rμrμ− 2 lμUrμU†)
+v^3 Tr(MU+M†U†) +iN/∂N −mNNN
+N(/v+^12 /ℓ ̃+^12 / ̃r)N −gAN(/a+^12 /ℓ ̃−^12 / ̃r)γ 5 N, (90.12)
where

vμ≡^12 i[u†(∂μu) +u(∂μu†)], (90.13)
aμ≡^12 i[u†(∂μu)−u(∂μu†)], (90.14)
̃lμ≡u†lμu , (90.15)
̃rμ≡urμu†. (90.16)
It is now convenient to set

lμ=lμaTa+bμ, (90.17)
rμ=raμTa+bμ. (90.18)
We have normalizedbμso that the corresponding charge is baryon number.
The SU(2) gauge fields of the Standard Model can now be identified as

g 2 Aaμ=laμ, (90.19)
and the electromagnetic gauge field as

eAμ=l^3 μ+rμ^3 +^12 bμ. (90.20)
90: Electroweak Interactions of Hadrons 548

Eq. (90.20) follows from reconciling eqs. (90.9) and (90.10) with the re-
quirement that the electromagnetic covariant derivativesof the proton field
p=N 1 and the neutron fieldn=N 2 be given by (∂μ−ieAμ)pand∂μn.
We can now find the hadronic parts of the currents that couple to the
gauge fields by differentiatingLwith respect to them, and then setting
them to zero. We find

JLaμ= (∂L/∂laμ)
∣∣
∣l=r=0
=^14 ifπ^2 TrTaU
↔
∂μU†+^12 Nu†Taγμ(1−gAγ 5 )uN
= +^12 fπ∂μπa−^12 εabcπb∂μπc+^12 NTaγμ(1−gAγ 5 )N+... , (90.21)
JRaμ= (∂L/∂rμa)
∣∣
∣
l=r=0
=^14 ifπ^2 TrTaU†
↔
∂μU+^12 NuTaγμ(1+gAγ 5 )u†N
=−^12 fπ∂μπa−^12 εabcπb∂μπc+^12 NTaγμ(1+gAγ 5 )N+... , (90.22)
JBμ= (∂L/∂bμ)
∣∣
∣
l=r=0
=NγμN. (90.23)
In the third lines of eqs. (90.21) and (90.22), we have expanded in inverse
powers offπ. We can now identify the currents that couple to the physical
Wμ±,Zμ, andAμfields as

J+μ=c 1 (JL^1 μ−iJL^2 μ)
=√^12 c 1 (fπ∂μπ++iπ^0
↔
∂μπ+) +^12 c 1 nγμ(1−gAγ 5 )p+... , (90.24)
J−μ=c 1 (JL^1 μ+iJL^2 μ)
=√^12 c 1 (fπ∂μπ−−iπ^0
↔
∂μπ−) +^12 c 1 pγμ(1−gAγ 5 )n+... , (90.25)
JZμ=J 3 μ−s^2 WJEMμ , (90.26)
J 3 μ=JL^3 μ
=^12 (fπ∂μπ^0 +iπ+
↔
∂μπ−)
+^14 pγμ(1−gAγ 5 )p−^14 nγμ(1−gAγ 5 )n+... , (90.27)
JEMμ =JL^3 μ+JR^3 μ+^12 JBμ
=iπ+
↔
∂μπ−+pγμp+... , (90.28)
90: Electroweak Interactions of Hadrons 549

wherec 1 is the cosine of the Cabibbo angle, and the interactions are spec-
ified by

Lint=√^12 g 2 Wμ+J−μ+√^12 g 2 Wμ−J+μ+sWecWZμJZμ+eAμJEMμ. (90.29)
For low-energy processes involvingW±orZ^0 exchange, we can use the
effective current-current interaction that we derived in section 88,

Leff= 2
√
2 GF(J+μJμ−+JZμJZμ). (90.30)
We should include both hadronic and leptonic contributionsto the currents.
Consider charged pion decay,π−→μ−νμ. The relevant terms in the
charged currents (neutral currents do not contribute) are

J−μ=√^12 c 1 fπ∂μπ−, (90.31)
J+μ=^12 Mγμ(1−γ 5 )Nm, (90.32)
whereMis the muon field andNmis the muon neutrino field. The relevant
term in the effective interaction is then

Leff=GFc 1 fπ∂μπ−Mγμ(1−γ 5 )Nm. (90.33)
The corresponding decay amplitude is

T=GFc 1 fπkμu 1 γμ(1−γ 5 )v 2 , (90.34)
where the four-momenta of the pion, muon, and antineutrino arek,p 1 ,
andp 2. Eq. (90.34) can be simplified by using /k = /p 1 + /p 2 along with
u 1 p/ 1 =−mμu 1 and /p 2 v 2 = 0; we get

T =−GFc 1 fπmμu 1 (1−γ 5 )v 2. (90.35)
We see thatT is proportional to the muon mass; sincemμ≫me, decay to
μ− ̄νμis preferred over decay toe− ̄νe.
SquaringT and summing over final spins, we find
〈|T|^2 〉= (GFc 1 fπmμ)^2 (− 8 p 1 ·p 2 )
= 4(GFc 1 fπmμ)^2 (m^2 π−m^2 μ). (90.36)

We used− 2 p 1 ·p 2 =p^21 +p^22 −(p 1 +p 2 )^2 =−m^2 μ+ 0 +m^2 πto get the second
line. We now have

Γ =
1
2 mπ
∫
dLIPS 2 (k)〈|T|^2 〉
=
|p 1 |
8 πm^2 π
〈|T|^2 〉
=
G^2 Fc^21 fπ^2 m^2 μmπ
4 π
(
1 −
m^2 μ
m^2 π
) 2
, (90.37)
90: Electroweak Interactions of Hadrons 550

where we used|p 1 |= (m^2 π−m^2 μ)/ 2 mπto get the last line. Since we deter-
mine the value ofGFfrom the decay rate of the muon (see section 88), the
charged pion decay rate allows us to fix the value ofc 1 fπ.
The value ofc 1 can be determined from the rate for the decay pro-
cessπ−→π^0 e− ̄νe, which we will calculate in problem 90.6. The relevant
hadronic term in the charged current is

J−μ=−√^12 ic 1 π^0
↔
∂μπ−, (90.38)
which depends onc 1 but notfπ. Comparison with experiment then yields
c 1 = 0.974. We note that the key feature of eq. (90.38) is that it involves
spin-zero hadrons that are members of an isospin triplet; eq. (90.38) applies
to any such hadrons, including nuclei. Thusc 1 can also be measured in
superallowed Fermi decays, which take a nucleus from one spin-zero state to
another spin-zero state with the same parity in the same isospin multiplet.
Having thus determinedc 1 , the charged pion decay rate yieldsfπ =
92 .4 MeV.
Next we consider neutron decay,n→pe− ̄νe. The relevant terms in the
charged currents (neutral currents do not contribute) are

J−μ=^12 c 1 pγμ(1−gAγ 5 )n , (90.39)
J+μ=^12 Eγμ(1−γ 5 )Ne, (90.40)
whereEis the electron field andNeis the electron neutrino field. The
relevant term in the effective interaction is then

Leff=√^12 GFc 1 pγμ(1−gAγ 5 )nEγμ(1−γ 5 )Ne. (90.41)
Consider a neutron with four-momentumpn= (mn, 0 ), and spin up along
thezaxis; the decay amplitude is

T=√^12 GFc 1 [upγμ(1−gAγ 5 )un][ueγμ(1−γ 5 )vν ̄], (90.42)
whereunun=^12 (1−γ 5 /z)(−p/n+mn). We take the absolute square ofT and
sum over the final spins. Since the maximum available kineticenergy is
mn−mp−me= 0.782 MeV≪mp, the proton is nonrelativistic, and we
can use the approximationspp·pe≃−mpEeandpp·pν ̄≃−mpE ̄νin addition
to the exact formulaepn·pe=−mnEeandpn·p ̄ν=−mnE ̄ν. After a tedious
but straightforward calculation, we find

〈|T|^2 〉= 16G^2 Fc^21 (1 + 3g^2 A)mnmpEeEν ̄
×
[
1 +a
pe·pν ̄
EeEν ̄
+A
ˆz·pe
Ee
+B
ˆz·p ̄ν
Eν ̄
]
, (90.43)
90: Electroweak Interactions of Hadrons 551

k 1 k k 1
k 2 k 2
l k
l k
l
μ
ν
l
μ
ν
1
l+k 2
l+k
2
1
k
Figure 90.1: One-loop diagrams contributing toπ^0 →γγ. The solid line is
a proton.

where thecorrelation coefficientsare given by

a=
1 −g^2 A
1 + 3gA^2
, A=
2 gA(1−gA)
1 + 3gA^2
, B=
2 gA(1 +gA)
1 + 3g^2 A
. (90.44)
When we integrate over the final momenta to get the total decayrate, the
correlation terms vanish, and so the rate is proportional toG^2 Fc^21 (1 + 3gA^2 ).
Since we get the value ofG^2 Fc^21 from the rate forπ−→π^0 e− ̄νe. the neutron
decay rate allows us to determine 1 + 3g^2 A. To get the sign ofgA, we need
a measurement of eitherAorB. (The antineutrino three-momentum can
be determined from the electron and proton three-momenta.)The result is
thatgA= +1.27. The measured values of the three correlation coefficients
are all consistent with eq. (90.44).
Finally, we consider the decay of the neutral pion into two photons,
π^0 →γγ. None of the terms in our chiral lagrangian, eq. (90.12), couple
a singleπ^0 to two photons. Therefore, without adding more terms, this
process does not occur at tree level. However, at the one-loop level, we
have the diagrams of fig. (90.1); a proton circulates in the loop. Let us
evaluate these diagrams. In section 83, we found that the coupling of the
π^0 to the nucleons is given by

Lπ (^0) NN=−^12 (gA/fπ)∂μπ^0 (pγμγ 5 p−nγμγ 5 n). (90.45)
This leads to aπ^0 ppvertex factor of^12 (gA/fπ)kργργ 5. The diagrams in
fig. (90.1) are then identical to the diagrams we evaluated insection 76,
and so the one-loop decay amplitude is
iT 1 −loop=^12 (gA/fπ)(ie)^2 ε 1 με 2 νkρCμνρ(k 1 ,k 2 ,k), (90.46)
where
kρCμνρ(k 1 ,k 2 ,k) =−
i
2 π^2
εμναβk 1 αk 2 β. (90.47)
Here we have chosen to renormalize so as to havek 1 μCμνρ(k 1 ,k 2 ,k) = 0 and
k 2 νCμνρ(k 1 ,k 2 ,k) = 0; this is required by electromagnetic gauge invariance.

90: Electroweak Interactions of Hadrons 552

Combining eqs. (90.46) and (90.47), we get

T 1 −loop=−
gAe^2
4 π^2 fπ
εαμβνk 1 αε 1 μk 2 βε 2 ν. (90.48)
This result is subject to higher-loop corrections. Note that diagrams with
extra internal pion lines attached to the nucleon loop are not suppressed by
any small expansion parameter. Thus we cannot trust the overall coefficient
in eq. (90.48).
Note that this amplitude would arise at tree level from an interaction

of the formLπ (^0) γγ∝π^0 εαμβνFμαFνβ. If we integrate out the nucleon fields
to get an effective lagrangian for the pions and photons alone, such a term
should appear.
There is a problem, however. The SU(2)L×SU(2)R×U(1)Vsymmetry
of the effective lagrangian implies that a pion field that has no derivatives
acting on it must be accompanied by at least one factor of a quark mass.
For example, we could haveLπ (^0) γγ∝iTr(MU−M†U†)εαμβνFμαFνβ. The
problem is that there are no quark-mass factors in eq. (90.48). So we have an
apparent contradiction between our explicit one-loop result, and a general
argument based on symmetry.
This contradiction is resolved by noting that the electromagnetic gauge
field results in an anomaly in the axial currentJA^3 μ≡JL^3 μ−JR^3 μ. In terms
of the quark doublet
Q=
(
U
D
)
, (90.49)
this current is
JA^3 μ=QT^3 γμγ 5 Q
=^12 Uγμγ 5 U −^12 Dγμγ 5 D, (90.50)
where we have suppressed the color indices. Using our results in sections
76 and 77, the anomalous divergence of this current is given by
∂μJA^3 μ=−
e^2
16 π^2
Tr(T^3 Q^2 )εμνρσFμνFρσ, (90.51)
where
Q=
(
+^230
0 −^13
)
(90.52)
is the electric charge matrix acting on the quark fields, and the trace in-
cludes a factor of three for color; we thus have
Tr(T^3 Q^2 ) = 3
(
1
2 (+
2
3 )
(^2) − 1
2 (−
1
3 )
2
)
= +^12 , (90.53)

90: Electroweak Interactions of Hadrons 553

and so

∂μJA^3 μ=−
e^2
32 π^2
εμνρσFμνFρσ. (90.54)
This formula is exact in the limit of zero quark mass.
Now using eqs. (90.21) and (90.22), we can write the axial current in
terms of the pion fields as

JA^3 μ≡JL^3 μ−JR^3 μ
=fπ∂μπ^0 +.... (90.55)
(We do not include the nucleon contribution because we are considering
the effective lagrangian for pions and photons after integrating out the
nucleons.) From eq. (90.55) we have∂μJA^3 μ=fπ∂^2 π^0 +...; Combining this
with eq. (90.54), we get

−∂^2 π^0 =
e^2
32 π^2 fπ
εμνρσFμνFρσ+O(fπ−^2 ). (90.56)
This equation of motion would follow from an effective lagrangian that
included an interaction term of the form

Lπ (^0) γγ=
e^2
32 π^2 fπ
π^0 εμνρσFμνFρσ. (90.57)
This interaction leads to aπ^0 →γγdecay amplitude of

T =−
e^2
4 π^2 fπ
εμνρσk 1 με 1 νk 2 ρε 2 σ. (90.58)
This amplitude receives no higher-order corrections ine^2 , but is subject
to quark-mass corrections; these are suppressed by powers ofm^2 π/(4πfπ)^2.
Comparing eq. (90.58) with eq. (90.48), we see the one-loop result (which
receives unsuppressed corrections) is too large by a factorofgA= 1.27.
SquaringT, summing over final spins, integrating overdLIPS 2 (k), and
multiplying by a symmetry factor of one half (because there are two iden-
tical particles in the final state), we ultimately find that the decay rate
is

Γ =
α^2 m^3 π
64 π^3 fπ^2
. (90.59)
This prediction is in agreement with the experimental result, which has an
uncertainty of about 7%.

Reference Notes
Electoweak interactions of hadrons are treated inGeorgiandRamond II.

90: Electroweak Interactions of Hadrons 554

Problems
90.1) Verify that the covariant derivatives in eqs. (90.7–90.10) transform
appropriately.

90.2) Verify that substituting eq. (90.11) into eq. (90.1) yields eq. (90.12).

90.3) Compute the rate for the decay processτ−→π−ντ. Look up the
measured value and compare with your result.

90.4) a) Verify eq. (90.43).

b) Compute the total neutron decay rate. Given the measured neu-
tron lifetime τ = 886 s, and usingGF= 1. 166 × 10 −^5 GeV−^2 and
c 1 = 0.974, computegA. Your answer is about 4% too high, because
we neglected loop corrections, and the Coulomb interactionbetween
the outgoing electron and proton.
90.5) Use your results from problems 88.7 and 89.5 to show that the neutron
decay rate is enhanced by a factor of 1 +π^2 αln(MW/mp). How much
of the 4% discrepancy is accounted for by this effect?

90.6) Compute the rate for the decay processπ−→π^0 e−ν ̄e. Note that,
sincemπ+−mπ 0 = 4.594 MeV≪mπ 0 , the outgoingπ^0 is nonrela-
tivistic. Compare your calculated rate with the measured value of
0 .397 s−^1 to determinec 1. Your answer is about 1% too low, due to
neglect of loop corrections.

90.7) Verify eq. (90.59). Express Γ in eV.

91: Neutrino Masses 555

91 Neutrino Masses (89)
Prerequisite: 89
Recall from sections 88 and 89 that a single generation of quarks and leptons
consists of left-handed Weyl fieldsqαi, ̄uα,d ̄α,ℓi, and ̄ein the representa-
tions (3, 2 ,+^16 ), ( ̄ 3 , 1 ,−^23 ), ( ̄ 3 , 1 ,+^13 ), (1, 2 ,−^12 ), and (1, 1 ,+1) of the gauge
group SU(3)×SU(2)×U(1). The Higgs field is a complex scalarφiin the
representation (1, 2 ,−^12 ). The Yukawa couplings among these fields that
are allowed by the gauge symmetry are

LYuk=−yεijφiℓje ̄−y′εijφiqαjd ̄α−y′′φ†iqαiu ̄α+ h.c.. (91.1)
After the Higgs field acquires its VEV, these three terms givemasses to the
electron, down quark, and up quark, respectively. The neutrino remains
massless. Thus, massless neutrinos are a prediction of the Standard Model.
However, there is now good experimental evidence that the three neutri-
nos actually have small masses. The data implies that mass ofthe heaviest
neutrino is in the range from 0.04 eV to 0.5 eV. To account for this, we must
extend the Standard Model.
Let us continue to consider a single generation. We introduce a new
left-handed Weyl field ̄ν in the representation (1, 1 ,0); this field does not
couple to the gauge fields at all, and its kinetic term is simplyiν ̄† ̄σμ∂μν ̄.
(The bar over theνin the field ̄νispart of the name of the field, and does
not denoteany sortof conjugation.) With this new field, we can introduce
a new Yukawa coupling of the form

LνYuk=− ̃yφ†iℓiν ̄+ h.c.. (91.2)
In unitary gauge, this becomes

LνYuk=−√^12 y ̃(v+H)(νν ̄+ ̄ν†ν†). (91.3)
We see that the neutrino mass is ̃m= ̃yv/

√
2.
If this was the end of the story, we would have no understanding of why
the neutrino mass is so much less than the other first-generation quark and
lepton masses; we would simply have to take ̃ymuch less thany,y′, and
y′′.
However, because ̄ν is in a real representation of the gauge group, we
are allowed by the gauge symmetry to add a mass term of the form

L ̄νmass=−^12 M( ̄νν ̄+ ̄ν† ̄ν†). (91.4)
HereMis an arbitrary mass parameter. In particular, it could be quite
large.

91: Neutrino Masses 556

Adding eqs. (91.3) and (91.4), we find a mass matrix of the form
Lν ̄νmass=−^12 (ν ̄ν)
(
0 ̃m
m M ̃
)(
ν
ν ̄
)
+ h.c.. (91.5)
If we takeM≫m ̃, then the eigenvalues of this mass matrix areMand
−m ̃^2 /M. (The sign of the smaller eigenvalue can be absorbed into the
phase of the corresponding eigenfield.) Thus, if ̃mis of the order of the
electron mass, then ̃m^2 /Mis less than 1 eV ifMis greater than 10^3 GeV.
So ̃ycan be of the same order as the other Yukawa couplings, providedM
is large. This is called theseesaw mechanism for getting small neutrino
masses. The eigenfield corresponding to the smaller eigenvalue is mostlyν,
and the eigenfield corresponding to the larger eigenvalue ismostly ̄ν.
Another way to get this result is to integrate out the heavy ̄ν field at
the beginning of our analysis. We get the leading term (in an expansion in
inverse powers ofM) by ignoring the kinetic energy of the ̄νfield, solving
the equation of motion for it that follows fromLν ̄mass+LνYuk, and finally
substituting the solution back intoL ̄νmass+LνYuk. The result is

LνYuk+mass=
y ̃^2
2 M
[
(φ†iℓi)(φ†jℓj) + h.c.
]
=−^12 mν(νν+ν†ν†)(1 +H/v)^2 , (91.6)
where

mν≡−
m ̃^2
M
=−
y ̃^2 v^2
2 M
. (91.7)
Again, we can absorb the minus sign in eq. (91.7) by making thefield re-
definitionν→iν.
The seesaw mechanism has a straightforward extension to three gen-
erations. Let us consider the fieldsℓiI, ̄eI, and ̄νI, whereI = 1, 2 ,3 is a
generation index. The most general Yukawa and mass terms we can write
down now read

LYuk+mass=−εijφiℓjIyIJ ̄eJ−φ†iℓiIy ̃IJν ̄J−^12 MIJν ̄I ̄νJ+ h.c. , (91.8)
whereyIJand ̃yIJare complex 3×3 matrices,MIJis a complexsymmetric
3 ×3 matrix, and the generation indices are summed. In unitary gauge,
this becomes

LYuk+mass=−√^12 (v+H)eIyIJ ̄eJ−√^12 (v+H)νIy ̃IJ ̄νJ−^12 MIJν ̄Iν ̄J+ h.c..
(91.9)
We can now integrate out the ̄νIfields; eq. (91.9) is then replaced with

LYuk+mass=−√^12 (v+H)eIyIJ ̄eJ−^12 (mν)IJ(νIνJ+νI†νJ†)(1+H/v)^2 , (91.10)
91: Neutrino Masses 557

where we have defined the complex symmetric neutrino mass matrix

(mν)IJ≡−^12 v^2 ( ̃yTM−^1 y ̃)IJ. (91.11)
We can make unitary transformations in generation space on the fields:
eI→EIJeJ, ̄eI→E ̄IJ ̄eJ, andνI→NIJνJ, whereE,E ̄, andNare inde-
pendent unitary matrices. The kinetic terms are unchanged (except for the
couplings to theW±, as we will discuss momentarily), and the matricesy
andmνare replaced withETyE ̄andNTmνN. We can choose the unitary
matricesE,E ̄, andNso thatETyE ̄andNTmνNare diagonal with posi-
tive real entriesyIandmνI. The neutrinosNIthen have massesmνI, and
the charged leptonsEIhave massesmeI=yIv/

√
In the neutral currents
J 3 μandJEMμ, we simply add a generation indexIto each field, and sum
over it. The charged currents are more complicated, however; they become
J+μ=ELI(X†)IJγμNLJ, (91.12)
J−μ=NLIXIJγμELK, (91.13)
whereX≡N†Eis the analog in the lepton sector of the CKM matrixV
in the quark sector.
One difference, though, betweenX andV is that the phases of the
MajoranaNIfields are fixed by the requirement that the neutrino masses
are real and positive. Thus we cannot change these phases to make the first
column ofXreal, as we did withV. Weareallowed to change the phases
of the DiracEIfields, so we can make the first row ofXreal. ThusXhas
9 −3 = 6 parameters, two more than the CKM matrixV.
The presence ofXin the charged currents leads to the phenomenon of
neutrino oscillations. A neutrino that is produced by scattering an electron
off a target will be a linear combinationXIJνJof the neutrinos of definite
mass. The different mass eigenstates propagate at different speeds, and
then (in a subsequent scattering) may become (if there is enough energy)
muons or taus rather than electrons. It is the observation ofneutrino
oscillations that leads us to believe that neutrinos do, in fact, have mass.

Reference Notes
Neutrino masses are discussed in detail inRamond II.

Problems
91.1) Show that introducing neutrino masses via the seesaw mechanism
results in lepton number no longer being conserved.

92: Solitons and Monopoles 558

92 Solitons and Monopoles (84)
Prerequisite: 84
Consider a real scalar fieldφwith lagrangian

L=−^12 ∂μφ∂μφ−V(φ), (92.1)
with
V(φ) =^18 λ(φ^2 −v^2 )^2. (92.2)

As we discussed in section 30, this potential yields two ground states or
vacua, corresponding to the classical field configurationsφ(x) = +vand
φ(x) =−v. After shifting the field by its VEV (either +vor−v), we find
that the particle mass ism=λ^1 /^2 v.
Let us consider this theory in two spacetime dimensions (onespace
dimensionxand timet). In this case,φandvare dimensionless, andλhas
dimensions of mass squared. In the quantum theory, the coupling is weak
ifλ≪m^2.
The case of one space dimension is interesting for the following reason.
The boundary of one-dimensional space consists of two points,x=−∞
andx= +∞. This topology of the spatial boundary is mirrored by the
topology of the space of vacuum field configurations, which also consists
of two points,φ(x) =−vandφ(x) = +v. In each vacuum,both spatial
boundary points (x=−∞andx= +∞) are mapped to thesamefield
value (either−v or +v). This is atrivial map. More interesting is the
identity map, wherex =−∞ is mapped toφ =−v, and x= +∞is
mapped toφ= +v. This map doesnotcorrespond to a vacuum; the field
must smoothly interpolate betweenφ=−vatx=−∞andφ= +vat
x= +∞, and this requires energy. The interesting question is whether it
can be done at the cost of afiniteamount of energy.
To make these notions more precise, we will look for a minimumen-
ergy, time-independent solution of the classical field equations, with the
boundary conditions

x→±∞lim φ(x) =±v. (92.3)
The total energy is given by

E=
∫+∞
−∞
dx
[
1
2 φ ̇
(^2) + 1
2 φ
′ (^2) +V(φ)
]

. (92.4)

The solution of interest is time independent, so we can set ̇φ= 0. We can
also rewrite the remaining terms inEas

E=
∫+∞
−∞
dx
[
1
2
(
φ′−
√
2 V(φ)
) 2
+
√
2 V(φ)φ′
]
92: Solitons and Monopoles 559

=
∫+∞
−∞
dx^12
(
φ′−
√
2 V(φ)
) 2
+
∫+v
−v
√
2 V(φ)dφ
=
∫+∞
−∞
dx^12
(
φ′−
√
2 V(φ)
) 2
+^23 (m^2 /λ)m. (92.5)
Since the first term in eq. (92.5) is positive, the minimum possible energy is
M≡^23 (m^2 /λ)m; this is much larger than the particle massmif the theory
is weakly coupled (λ≪m^2 ). Requiring the first term in eq. (92.5) to vanish
yieldsφ′=

√
2 V(φ), which is easily integrated to get
φ(x) =vtanh
(
1
2 m(x−x^0 )
)
, (92.6)
wherex 0 is a constant of integration. The energy density is localized near
x=x 0 , and goes to zero exponentially fast for|x−x 0 |> 1 /m.
This solution is asoliton, a solution of the classical field equations with
an energy density that is localized in space, and that does not dissipate or
change its shape with time. In this case (and in all cases of interest to us),
its existence is related to the topology of the boundary of space and the
topology of the set of vacua, and the existence of a nontrivial map from the
boundary of space to the set of vacua.
Given eq. (92.6), we can get other soliton solutions by making a Lorentz
boost; these solutions take the form

φ(x,t) =vtanh
(
1
2 γm(x−x^0 −βt)
)
, (92.7)
whereγ= (1−β^2 )−^1 /^2 ; their energy isE=γM= (p^2 +M^2 )^1 /^2 , where
M =^23 (m^2 /λ)mis the energy of the soliton at rest, and p=γβM is
the momentum of the soliton, found by integrating the momentum density
T^01 =φ′∂^0 φ.
We see that the soliton behaves very much like a particle. We may
expect that, in the quantum theory, the soliton will correspond to a new
species of particle with massM, in addition to the elementary field excita-
tion with massm.
The soliton solution is still interesting if there is more than one spatial
dimension. In that case, eq. (92.6) describes adomain wall, a structure that
is localized in one particular spatial direction, but extended in the others.
The wall has a surface tension (energy per unit transverse area) given by
σ=^23 m^3 /λ.
Having found a theory that has a soliton that is localized inonespatial
direction, let us try to find a theory that has a soliton that islocalized in
twospatial directions. In two space dimensions, the spatial boundary has
the topology of a circle, denoted by the symbol S^1. There is no smooth

92: Solitons and Monopoles 560

nontrivial map from a circle to two points; continuity of themap requires
the entire circle to be mapped into one of the two points. But there do
exist smooth nontrivial maps from one circle to another circle, as we will
discuss momentarily.
So, we would like to find a theory whose vacua have the topologyof
a circle. To this end, let us consider a complex scalar fieldφ(x), with
lagrangian
L=−∂μφ†∂μφ−V(φ), (92.8)

where
V(φ) =^14 λ(φ†φ−v^2 )^2. (92.9)

The vacuum field configurations are

φ(x) =veiα, (92.10)
whereαis an arbitrary angle. This angle specifies a point on a circle, and
so the space of vacua does indeed have the topology of S^1.
Let us writex=r(cosφ,sinφ); then the angleφspecifies a point on
the spatial circle at infinity. We can specify a map from the spatial circle
to the vacuum circle by givingαas a function ofφ. In order forφ(x) to be
single valued, this function must obeyα(φ+ 2π) =α(φ) + 2πn, where the
integernis thewinding numberof the map: we wind around the vacuum
circlentimes for every one time that we wind around the spatial circle.
(Ifnis negative, the vacuum winding is opposite in direction to the spatial
winding.) An example of a map with winding numbernisU(φ) =einφ.
Settingn= 0 then yields the trival map, n= 1 the identity map, and
n=−1 the inverse of the identity map.
Given a smooth mapU(φ), its winding number can be written as

n=
i
2 π
∫ 2 π
0
dφ U∂φU†, (92.11)
whereU†is the complex conjugate ofU. To verify that eq. (92.11) agrees
with our previous definition, we first check that plugging in our example
map indeed yields the correct value of the winding number. Wethen show
that the right-hand side of eq. (92.11) is invariant under smooth deforma-
tions ofU(φ); see problem 92.2. Thus anyU(φ) that can be smoothly
deformed toeinφhas winding numbern.
Next, we want to look for a finite-energy solution of the classical field
equations for the theory specified by eqs. (92.8) and (92.9),with the bound-
ary condition

rlim→∞φ(r,φ) =vU(φ), (92.12)
92: Solitons and Monopoles 561

with U(φ) corresponding to a map with nonzero winding number. We
therefore make the ansatz

φ(r,φ) =vf(r)einφ, (92.13)
wheref(r) is a real function that obeysf(∞) = 1. We must also have
f(0) = 0 so that∇φ(r,φ) is well defined atr= 0.
Alas, it is easy to see that there is no finite-energy solutionof this form.
The gradient of the field is

∇φ=v
[
f′(r)ˆr+inr−^1 f(r)φˆ
]
einφ, (92.14)
and the gradient energy density is

|∇φ|^2 =v^2
[
f′(r)^2 +n^2 r−^2 f(r)^2
]
. (92.15)

At larger,f(r) must approach one; then the integral over the second term
in eq. (92.15) diverges logarithmically,

∫
d^2 x|∇φ|^2 ∼ 2 πn^2 v^2
∫∞
dr
r
. (92.16)
So the energy is infinite. This is, in fact, a very general result, known as
Derrick’s theorem: with scalar fields only, there are no finite-energy, time-
independent solitons that are localized in more than one dimension. The
problem is that the gradient energy always diverges at largedistances from
the putative soliton’s core.
To get solitons that are localized in more than one dimension, we must
introduce gauge fields. Note that the lagrangian of eq. (92.8) has a global
U(1) symmetry. Let us gauge this U(1) symmetry, so that the lagrangian
becomes
L=−(Dμφ)†Dμφ−V(φ)−^14 FμνFμν, (92.17)

where
Dμφ=∂μφ−ieAμφ , (92.18)

andV(φ) still given by eq. (92.9). The gauge symmetry is therefore sponta-
neously broken, and the mass of the vector particle ismV=ev. The mass
of the scalar particle ismS=λ^1 /^2 v.
The gradient energy density of the scalar field is now

|Dφ~ |^2 =|(∇−ieA)φ|^2. (92.19)
Thus we have the opportunity to chooseAso as to partially cancel the
badly behaved second term in eq. (92.14). To see how to do this, recall that

92: Solitons and Monopoles 562

a gauge transformation in this theory takes the form

φ→Uφ , (92.20)
Aμ→UAμU†+ieU∂μU†, (92.21)
whereUis a 1×1 unitary matrix that is a function of spacetime. Asr→∞,
our ansatz forφ, eq. (92.13), corresponds to a gauge transformation of a
vacuum,φ=v, byU=einφ. The corresponding transformation ofAμ= 0
is

rlim→∞A(r,φ) =eiU∇U†
=
n
er
φ .ˆ (92.22)
Before making the gauge transformation, we haveφ=vandAμ= 0, and
soDμφ= 0; by gauge invariance, this must be true after the transformation
as well. Indeed, it is easy to check that, withAgiven by eq. (92.22), we
have (∇−ieA)veiφ= 0.
Forn 6 = 0, the gauge transformationU =einφislarge: it cannot be
smoothly deformed toU= 1. This implies that we cannot extend it from
r=∞into the interior of space without meeting anobstruction, a point
whereU(r,φ) is ill defined. For example, the simplest attempt at such an
extension,U(r,φ) =einφ, is ill defined atr= 0. Near the obstruction,
the fieldsφandAmust deviate from a gauge transformation of a vacuum.
This deviation costs energy, and results in a soliton.
Our ansatz for a soliton in the theory specified by eq. (92.17)is then

φ(r,φ) =vf(r)U(φ), (92.23)
A(r,φ) =iea(r)U(φ)∇U†(φ), (92.24)
whereU(φ) =einφ, and we requiref(∞) =a(∞) = 1 (so that the solution
approaches a large gauge transformation of a vacuum asr → ∞) and
f(0) =a(0) = 0 (so thatAand∇φare well defined atr= 0). Forn= 1,
this soliton is aNielsen–Olesen vortex.
The nonzero vector potential results in a perpendicular magnetic field

B=∇×A
=
1
r
(
∂
∂r
(rAφ)−
∂
∂φ
Ar
)
ˆz
=
n
e
a′(r)
r
z .ˆ (92.25)
92: Solitons and Monopoles 563

The corresponding magnetic flux is

Φ =
∫
dS·B
= limr→∞
∫
dℓ·A
=
i
e
rlim→∞a(r)
∫ 2 π
0
dφ U∂φU†
=
2 πn
e
. (92.26)
Here the second line follows from Stokes’ theorem, the thirdfrom eq. (92.24),
and the fourth from eq. (92.11).
The energy of the soliton is

E=
∫
d^2 x
[
|(∇−ieA)φ|^2 +V(φ) +^12 B^2
]
. (92.27)

Substituting in our ansatz, eqs. (92.23) and (92.24), we get

E= 2πv^2
∫∞
0
dr r
[
f′^2 +
n^2
r^2
(a−1)^2 f^2 +^14 λv^2 (f^2 −1)^2 +
n^2
e^2 v^2 r^2
a′^2
]
. (92.28)

It is convenient to define a dimensionless radial coordinateρ≡evr=mVr.
Let us also defineβ^2 ≡λ/e^2 =m^2 S/m^2 V. Then eq. (92.28) becomes

E= 2πv^2
∫∞
0
dρρ
[
f′^2 +
n^2
ρ^2
(a−1)^2 f^2 +^14 β^2 (f^2 −1)^2 +
n^2
ρ^2
a′^2
]
, (92.29)
where a prime now denotes a derivative with respect toρ. We can find the
equations obeyed byf(ρ) anda(ρ) either by substituting the ansatz into
the equations of motion, or by applying the variational principle directly
to eq. (92.29). Either way, the result is

f′′+
f′
ρ
−
n^2 f
ρ^2
(1−a)^2 +^12 β^2 (1−f^2 )f= 0, (92.30)
a′′−
a′
ρ
+ (1−a)f^2 = 0, (92.31)
with the boundary conditionsa(0) =f(0) = 0 anda(∞) =f(∞) = 1.
Eqs. (92.30) and (92.31) have no closed-form solution. However, for
ρ≪1, we can show thata(ρ)∼ρ^2 andf(ρ)∼ρn; and forρ≫1, that
1 −a(ρ)∼e−ρ and 1−f(ρ)∼e−cρ, wherec= min(β,2); see problem
92.4. Fornandβof order one, the integral in eq. (92.29) also results in a
number of order one, and so we haveE∼ 2 πv^2. Forβ >1, it is possible
to prove aBogomolny bound,E > 2 πv^2 |n|. In this case, a soliton with

92: Solitons and Monopoles 564

winding numbernis unstable against breaking up into|n|solitons, each
with winding number one (or minus one, ifnis negative).
Once we have our soliton solution, we can translate and/or boost it; thus
we expect the soliton to behave like a particle in two space dimensions. In
three space dimensions, the soliton becomes aNielsen-Olesen string(also
called agauge string), a structure that is localized in two directions, but
extended in the third. Such strings can bend, and even form closed loops.
In certain unified theories (see section 97), gauge strings may have formed
in the early universe; they are then calledcosmic strings.
Now let us try to find a soliton that is localized inthreespatial direc-
tions. In three space dimensions, the spatial boundary has the topology of
a two-dimensional sphere S^2. There are smooth nontrivial maps from S^2 to
S^2 , as we will discuss momentarily, so let us look for a theory whose vacua
have the topology of S^2.
Consider three real scalar fieldsφa,a= 1, 2 ,3, with lagrangian

L=−^12 ∂μφa∂μφa−V(φ), (92.32)
where
V(φ) =^18 λ(φaφa−v^2 )^2. (92.33)

The vacuum field configurations are

φa(x) =vφˆa, (92.34)
where ˆφis an arbitrary unit vector. This unit vector specifies a point on a
two-sphere, and so the space of vacua does indeed have the topology of S^2.
Let us writex=r(sinθcosφ,sinθsinφ,cosθ); then the polar and az-
imuthal anglesθandφspecify a point on the spatial two-sphere at infinity.
We can specify a map from the spatial two-sphere to the vacuumtwo-
sphere by giving ˆφas an (appropriately periodic) function ofθandφ. We
can define a winding numbernthat counts the number of times the vacuum
two-sphere covers the spatial two-sphere, withnnegative if the orientation
is reversed. An example of a map with winding numberncan be con-
structed by taking the polar angle of ˆφto beθ, and the azimuthal angle to
benφ. Settingn= 1 then yields the identity map, andn=−1 the inverse
of the identity map.
Given a smooth map ˆφa(θ,φ), its winding number can be written as

n=
1
8 π
∫
d^2 θεabcεijφˆa∂iφˆb∂jφˆc, (92.35)
whered^2 θ=dθ dφ,∂ 1 =∂/∂θ,∂ 2 =∂/∂φ, andε^12 =−ε^21 = +1. To
verify that eq. (92.35) agrees with our previous definition,we first check

92: Solitons and Monopoles 565

that plugging in our example map indeed yields the correct value of the
winding number; see problem 92.5. We then show that the right-hand
side of eq. (92.35) is invariant under smooth deformations of ˆφa(θ,φ); see
problem 92.6. It is also worthwhile to note that the right-hand side of
eq. (92.35) is invariant under a change of coordinates, because the jacobian
ford^2 θis cancelled by the jacobian for∂ 1 ∂ 2. This is of course closely related
to the invariance under smooth deformations, since one way to make such
a deformation is via a coordinate change.
Next, we want to look for a finite-energy solution of the classical field
equations with nonzero winding number, but we already know that these
will not exist unless we introduce gauge fields. We thereforetakeφato be
in the adjoint representation of an SU(2) gauge group. The lagrangian is
now
L=−^12 (Dμφ)a(Dμφ)a−V(φ)−^14 FaμνFμνa , (92.36)

where

(Dμφ)a=∂μφa+eεabcAbμφc, (92.37)
Fμνa =∂μAaν−∂νAaμ+eεabcAbμAcν, (92.38)
andV(φ) is given by eq. (92.33). We have called the gauge couplingefor
reasons that will become clear in a moment.
The gauge symmetry is spontaneously broken to U(1). If we take the
vacuum field configuration to beφa =vδa^3 , then theA^3 μ field remains
massless; we will think of it as the electromagnetic field. The complex
vector fieldsWμ±= (A^1 μ∓iA^2 μ)/

√
2 get a massmW=ev, and have electric
charge ±e. (This is the reason for calling the gauge coupling e.) This
theory, known as theGeorgi-Glashow model, was once considered as an
alternative to the Standard Model of electroweak interactions (but is now
ruled out, because it does not have aZ^0 boson).
When the vacuum field configuration isφa=vδa^3 , the electromagnetic
field strength isFμν=∂μA^3 ν−∂νA^3 μ. We can write down a gauge-invariant
expression that reduces toFμνwhen we setφa=vδa^3 ; this expression is

Fμν= ˆφaFμνa −e−^1 εabcφˆa(Dμφˆ)b(Dνφˆ)c. (92.39)
Here ˆφa=φa/|φ|, where|φ|= (φaφa)^1 /^2. We can, in fact, use eq. (92.39) as
the definition of the electromagnetic field strength at any spacetime point
where|φ|6= 0. (If|φ|= 0, the SU(2) symmetry is unbroken, and there is no
gauge-invariant way to pick out a particular component of the nonabelian
field strengthFμνa.) If we substitute in eqs. (92.37) and (92.38), and make
repeated use of ˆφaφˆa= 1 and the identityεabcεade=δbdδce−δbeδcd, it is

92: Solitons and Monopoles 566

possible to rewrite eq. (92.39) as

Fμν=∂μ( ˆφaAaν)−∂ν( ˆφaAaμ)−e−^1 εabcφˆa∂μφˆb∂νφˆc. (92.40)
In particular, the magnetic field is

Bi=^12 εijkFjk
=εijk∂j( ˆφaAak)−(2e)−^1 εijkεabcφˆa∂jφˆb∂kφˆc. (92.41)
Let us consider the magnetic flux through a sphere at spatial infinity;
this is given by Φ =

∫
dS·B, wheredSk=r^2 sinθdθ dφxˆk, and ˆx=x/r
is a radially outward unit vector. The first term in eq. (92.41) forBis
∇×( ˆφaAa); since this is a curl, it has zero divergence, and thereforezero
surface integral. From eq. (92.35), we see that the second term in eq. (92.41)
results in

Φ =−
4 πn
e
. (92.42)
This flux implies that any soliton with nonzero winding number is amag-
netic monopolewith magnetic chargeQM= Φ. (In Heaviside-Lorentz units,
the Coulomb field of an electric point chargeQEisEi=QExˆi/ 4 πr^2 , and
so the total electric flux isQE. We adopt the same convention for magnetic
charge.)
If we add a field in the fundamental representation of SU(2), then the
component fields have electric charges±^12 e. This is the smallest electric
charge we can get, and all possible electric charges are integer multiples
of it. Eq. (92.42) tells us that all possible magnetic charges are integer
multiples of 4π/e. Thus the possible electric and magnetic charges obey
theDirac charge quantization condition, which is

QEQM= 2πk , (92.43)
wherekis an integer. This condition can be derived from general consid-
erations of the quantum properties of monopoles.
Now let us turn to the explicit construction of a soliton solution. This
simplest case to consider is provided by the identity map (which has winding
numbern= 1); the soliton we will find is the’t Hooft-Polyakov monopole.
The boundary condition on the scalar field is

rlim→∞φa(x) =vxa/r. (92.44)
We can find the appropriate boundary condition on the gauge field by
requiring (Dμφ)a= 0 in the limit of larger. This condition yields

∂i(xa/r) +eεabcAbixc/r= 0. (92.45)
92: Solitons and Monopoles 567

We have∂i(xa/r) = (r^2 δai−xaxi)/r^3. Next we multiply byrxjεjda, and
use the identityεjdaεabc=δjbδdc−δjcδdbto get

εdijxj+e(xdxjAji−r^2 Adi) = 0. (92.46)
If we ingore the first term in the parentheses, we findAdi=εdijxj/er^2. But
thenxdAdi= 0, and so the first term in the parentheses vanishes. Thus we
have found the needed asymptotic behavior ofAai. Our ansatz is therefore

φa(x) =vf(r)xa/r , (92.47)
Aai(x) =a(r)εaijxj/er^2. (92.48)
We requiref(∞) =a(∞) = 1 (so thatAaiandφahave the desired asymp-
totic limits) andf(0) =a(0) = 0 (so thatAai andφa are well defined at
r= 0).
The total energy of the soliton (which we will callM, because it is the
mass of the monopole) is given by

M=
∫
d^3 x
[
1
2 B
a
iB
a
i+
1
2 (Diφ)
a(Diφ)a+V(φ)
]
. (92.49)

The nonabelian magnetic field is

Bia=^12 εijkFjka
=εijk∂jAak+^12 eεijkεabcAbjAck. (92.50)
If we write eq. (92.48) asAai =εaijKj, then after some manipulation we
find that eq. (92.50) becomesBai =∂aKi−δai∂jKj+KaKi. Plugging in
Ki=a(r)xi/er^2 then yields

Bia=−
1
e
[
a′
r
(
δai−xˆaˆxi
)
+
2 a−a^2
r^2
ˆxaxˆi
]
. (92.51)

The magnetic field energy then becomes

1
2 B
a
iB
a
i =
1
2 e^2 r^4
[
2 r^2 a′^2 + (2a−a^2 )^2
]
. (92.52)

The covariant derivative of the scalar field is

(Diφ)a=v
[
(1−a)f
r
(
δai−xˆaxˆi
)
+f′ˆxaˆxi
]
. (92.53)

The scalar gradient energy density then becomes

1
2 (Diφ)
a(Diφ)a= v
2
2 r^2
[
2(1−a)^2 f^2 +r^2 f′^2
]
. (92.54)

92: Solitons and Monopoles 568

The scalar potential energy density is

V(φ) =^18 λv^4 (f^2 −1)^2. (92.55)
We can plug eqs. (92.52), (92.54), and (92.55) into eq. (92.49), and then
use the variational principle to get the second-order differential equations
obeyed byf(r) anda(r).
We can get a lower bound onMby performing a trick analogous to the
one we used in eq. (92.5). We write

1
2 B
a
iB
a
i+
1
2 (Diφ)
a(Diφ)a= 1
2 [B
a
i+ (Diφ)
a] (^2) −Ba
i(Diφ)
a. (92.56)
We can apply the distribution rule for covariant derivatives (see problem
70.5) to rewrite the last term asBia(Diφ)a=∂i(Baiφa)−(DiBi)aφa. Then
we note that the Bianchi identity (see problem 70.6) implies(DiBi)a= 0.
ThusBia(Diφ)a=∂i(Biaφa), and this is a total divergence. Then Gauss’s
theorem yields ∫
d^3 x∂i(Biaφa) =
∫
dSiBaiφa, (92.57)
where the integral is over the surface at spatial infinity. Onthis surface,
we haveφa=vˆxa.
Next we use eq. (92.39). At spatial infinity, the covariant derivatives
ofφvanish; thus we haveBaiφa=vBi, whereBiis the magnetic field of
electromagnetism. We can now see that the right-hand side ofeq. (92.57)
evaluates tovΦ, where Φ =QM=− 4 πn/eis the magnetic charge of the
monopole.
In our case,n= 1 andQMis negative; thus the last term in eq. (92.56)
integrates tov|QM|. (For the case of positiveQM, we can swap the plus
and minus signs in eq. (92.56) to get the same result.) Thus the mass of
the monopole, eq. (92.49), can be written as
M=
4 π|n|v
e

+
∫
d^3 x
[
1
2 [B
a
i+ (signn)(Diφ)
a] (^2) +V(φ)
]
, (92.58)
Both terms in the integrand of eq. (92.58) are positive, and so we have a
Bogomolny bound on the mass of the monopole. Forλ >0, a monopole
with winding numbernis unstable against breaking up into|n|monopoles,
each with winding number one (or minus one, ifnis negative).
UsingmW=evandα=e^2 / 4 π, we can write the Bogomolny bound as
M≥
mW
α
|n|. (92.59)
Sinceα≪1, the monopole is much heavier than theWboson.
Alas, the Georgi-Glashow model, which has monopole solutions, is not
in accord with nature, while the Standard Model, which is in accord with

92: Solitons and Monopoles 569

nature, does not have monopole solutions. This is because, in the Standard
Model, electric charge is a linear combination of an SU(2) generator and
the U(1) hypercharge generator. Nothing prevents us from introducing
an SU(2) singlet field with an arbitrarily small hypercharge. Such a field
would have an arbitrarily small electric charge (in units ofe), and then
the Dirac charge quantization condition would preclude theexistence of
magnetic monopoles.
This disappointing situation is remedied in unified theories (see section
97), where the gauge group has a single nonabelian factor like SU(5). In
unified theories, the monopole mass is of ordermX/α, wheremXis the mass
of a superheavy vector boson; typicallymX∼ 1015 GeV.
Returning to the Georgi-Glashow model, we can saturate the Bogo-
molny bound if we consider the formal limit ofλ→0; thenV(φ) vanishes.
(This limit is formal because we need a nonzero potential to fix the magni-
tude ofφat infinity.) Then we saturate the bound ifBia=−(signn)(Diφ)a.
In the case of the ’t Hooft-Polyakov monopole, we haven= 1, andBai
and (Diφ)a are given by eqs. (92.51) and (92.53). Matching the coeffi-
cients ofδai−ˆxaxˆiand ˆxaxˆiyields a pair of first-order differential equa-
tions. These look nicer if we introduce the dimensionless radial coordinate
ρ≡evr=mWr; then we find

a′= (1−a)f , (92.60)
f′= (2a−a^2 )/ρ^2 , (92.61)
where a prime now denotes a derivative with respect toρ. These equations
have a closed-form solution,

a(ρ) = 1−
ρ
sinhρ
, (92.62)
f(ρ) = cothρ−^1 ρ. (92.63)
This is theBogomolny-Prasad-Sommerfeld (or BPS for short) solution.
A soliton that saturates a Bogomolny bound is generically called aBPS
soliton.

Reference Notes
Discussions of solitons, and their relation to the theory ofhomotopy groups,
can be found inColemanandWeinberg II.

Problems
92: Solitons and Monopoles 570

92.1)Derrick’s theoremsays that, in a theory with scalar fields only, there
are no solitons localized in more than one dimension. To prove this,
consider a theory inDspace dimensions with a set of real scalar fields
φi; any complex scalar fields are written as a pair of real ones. The
lagrangian isL=−^12 ∂μφi∂μφi−V(φi), withV(φi)≥0. Suppose
we have a soliton solutionφi(x); its energy isE =T+U, where
T=^12

∫
dDx(∇φi)^2 andU=
∫
dDxV(φi).
a) Now considerφi(x/α), whereαis a positive real number. Show
that, for this field configuration, the energy isE(α) =αD−^2 T+αDU.
b) Argue that we must haveE′(1) = 0.
c) Use this to prove the theorem.
92.2) The winding numbernfor a map from S^1 →S^1 is given by eq. (92.11),
whereU†U= 1. We will prove thatnis invariant under an infinites-
imal deformation ofU. Since any smooth deformation can be made
by compounding infinitesimal ones, this will prove thatnis invariant
under any smooth deformation.
a) Consider an infinitesimal deformation ofU,U→U+δU. Show
thatδU†=−U†^2 δU.
b) Use this result to show thatδ(U∂φU†) =−∂φ(U†δU).
c) Use this to show thatδn= 0.

92.3) Show that ifUn(φ) andUk(φ) are maps from S^1 →S^1 with winding
numbersnandk, thenUn(φ)Uk(φ) is a map with winding number
n+k. Hint: consider smoothly deformingUn(φ) to equal one for
0 ≤φ≤π. How shouldUk(φ) be deformed?

92.4) Verify the statements made about the solutions to eqs.(92.30) and
(92.31) in the limit of large and smallρ.

92.5) Use eq. (92.35) to compute the winding number for the map specified
by ˆφ= (sinθcosnφ,sinθsinnφ,cosθ).

92.6) The winding numbernfor a map from S^2 →S^2 is given by eq. (92.35),
where ˆφaφˆa= 1. We will prove thatnis invariant under an infinites-
imal deformation of ˆφ. Since any smooth deformation can be made
by compounding infinitesimal ones, this will prove thatnis invariant
under any smooth deformation.
a) Consider an infinitesimal deformation of ˆφ, ˆφ→φˆ+δφˆ. Show
that ˆφ·δφˆ= 0 and that ˆφ·∂iφˆ= 0.
b) Use these results to show thatεabcδφˆa∂iφˆb∂jφˆc= 0.
c) Use this to show thatδn= 0.

93: Instantons and Theta Vacua 571

93 Instantons and Theta Vacua (92)
Prerequisite: 92
Consider SU(2) gauge theory, with gauge fields only. The classical field con-
figuration corresponding to the ground state isFμνa = 0. This implies that
the vector potentialAaμis a gauge transformation of zero,Aμ=AaμTa=

giU∂μU†.
Let us restrict our attention to gauge transformations thatare time
independent,U =U(x). This fixestemporal gauge,A 0 = 0. We will also
impose the boundary condition thatU(x) approaches a particular constant
matrix as|x|→∞, independent of direction. This is equivalent to adding
a spatial “point at infinity” whereUhas a definite value; space then has
the topology of a three-dimensional sphere S^3.
Can everyU(x) be smoothly deformed into every otherU(x)? If the
answer isyes, then all these field configurations are gauge equivalent, and
they correspond to a single quantum vacuum state. If the answer isno, then
there must be more than one quantum vacuum state. To see why, suppose
thatU(x) andU ̃(x) cannot be smoothly deformed into each other. The
associated vector potentials,Aμ=igU∂μU†andA ̃μ=igU∂ ̃ μU ̃†, are both
gauge transformations of zero, and so bothFμνandF ̃μνvanish. However, if
we try to smoothly deformAμintoA ̃μ, we must pass through vector poten-
tials that arenotgauge transformations of zero, and whose field strengths
therefore donot vanish. These nonzero field strengths imply nonzero en-
ergy: there is an energy barrier between the field configurationsAμand
A ̃μ. Therefore, they represent two different minima of the hamiltonian in
the space of classical field configurations. Different minimain the space of
classical field configurations correspond to different vacuum states in the
quantum theory.
It turns out that everyU(x) cannotbe smoothly deformed into every
otherU(x); the field configurations specified byU(x) are classified by a
winding number. To see this, we first note that any 2×2 special unitary
matrixUcan be written in the form

U=a 4 +i~a·~σ , (93.1)
wherea 4 and the three-vector~aare real, and

~a^2 +a^24 = 1 ; (93.2)
see problem 93.1. Thusaμ≡(~a,a 4 ) specifies a euclidean four-vector of unit
length,aμaμ= 1, and hence a point on a three-sphere. We will call this
the vacuum three-sphere. Since our boundary conditions give space the

93: Instantons and Theta Vacua 572

topology of a three-sphere,U(x) provides a map from the spatial three-
sphere to the vacuum three-sphere. We can define a winding numbern
that counts the number of times the vacuum three-sphere covers the spatial
three-sphere, withnnegative if the orientation is reversed.
It is convenient to specify the spatial three-sphere by a euclidean four-
vectorzμ≡(~z,z 4 ) of unit length,zμzμ= 1. An explicit relation between
zμ andxcan be constructed by (for example) stereographic projection:
we take ˆz=~z/|~z|= ˆx, and|~z|= 2r/(1+r^2 ),z 4 = (1−r^2 )/(1+r^2 ), where
r=|x|. Then we can construct an example of a map from the spatial S^3
to the vacuum S^3 with winding numbernby taking the two polar angles
ofaμto be equal to the two polar angles ofzμ, and the azimuthal angle of
aμto be equal tontimes the azimuthal angle ofzμ. (The polar angles run
from 0 toπ, and the azimuthal angle from 0 to 2π.)
Given a smooth mapU(x), its winding number can be written as

n=
− 1
24 π^2
∫
d^3 xεijkTr[(U∂iU†)(U∂jU†)(U∂kU†)]. (93.3)
Here we have used the originalxcoordinates, but we could also use the
angles that specifyzμ: the integral in eq. (93.3) is invariant under a change
of coordinates, because the jacobian ford^3 xis cancelled by the jacobian
for∂ 1 ∂ 2 ∂ 3. To verify that eq. (93.3) agrees with our previous definition, we
first check that plugging in our example map indeed yields thecorrect value
of the winding number; see problem 93.5. We then show that theright-
hand side of eq. (93.3) is invariant under smooth deformations ofU(x); see
problem 93.3.
So, we have concluded that SU(2) gauge theory has an infinite number
of classical field configurations of zero energy, distinguished by an integer
n, and separated by energy barriers. This is analogous to a scalar field
theory with a potential

V(φ) =λv^4 [1−cos(2πφ/v)]. (93.4)
This potential has minima atφ=nv, wherenis an integer. Let|n〉be
the quantum state corresponding to the minimum atφ=nv. Generically,
between two quantum states|n〉and|n′〉that are separated by an energy
barrier, there is a tunneling amplitude of the form

〈n′|H|n〉∼e−S, (93.5)
whereHis the hamltonian, andSis the euclidean action for a classical
solution of the euclidean field equations that mediates between the field
configuration corresponding tonatt=−∞, and the field configuration
corresponding ton′att= +∞. In the scalar field theory, this solution

93: Instantons and Theta Vacua 573

is independent ofx. Thus,Sscales like the volume of spaceV, and so
〈n′|H|n〉vanishes in the infinite volume limit. The minima of eq. (93.4)
therefore remain exactly degenerate in the quantum theory.
Things are different in the SU(2) gauge theory. In this case, there is
a classical solution of the euclidean field equations that mediates between
states with winding numbersnandn′, and that has an action that stays
fixed and finite in the infinite-volume limit. The value of thisaction is
S=|n′−n|S 1 , whereS 1 = 8π^2 /g^2 , andgis the Yang-Mills coupling con-
stant. Forn′ =n+ 1, this solution is theinstanton. The instanton is
localized in all four euclidean directions. Forn′=n−1, the solution is
theantiinstanton. For|n′−n|>1, the solution is adilute gasof|n′−n|
instantons (or antiinstantons, ifn′−nis negative) distributed throughout
euclidean spacetime.
We will shortly construct the instanton and examine its properties, but
first we study the consequences of its existence. For SU(2) gauge theory,
eq. (93.5) reads
〈n′|H|n〉∼e−|n
′−n|S 1

. (93.6)

These matrix elements depend only onn′−n, and soHcan be diagonalized
bytheta vacuaof the form

|θ〉=
+∑∞
n=−∞
e−inθ|n〉; (93.7)
see problem 93.2. For weak coupling,S 1 ≫1, and so we can neglect all
matrix elements ofHexcept those withn′=n±1. Then we find that the
energy of a theta vacuum is proportional to−cosθ. (We are of course free
to add a constant toHso that the lowest lying state, the theta vacuum
withθ= 0, has energy zero.)
We have derived these results in the weak-coupling regime. However,
we are discussing properties of low-energy states, and the gauge coupling
becomes large at low energies. Therefore we must consider the theory to
be in the strong-coupling regime. How does this affect our conclusions?
The topological properties of the gauge fields are independent of the
value of the coupling constant, so we still expect vacuum states labeled by
the winding numbernto exist. We also expect that〈n′|H|n〉will depend
only on|n′−n|. To see this, consider making a gauge transformation by
Uk(x), where Uk(x) has winding numberk. The product of two maps
with winding numbersnandkis a map with winding numbern+k; see
problem 93.4. Thus, making a gauge transformation byUk(x) converts a
field configuration with winding numbernto one with winding number
n+k. In the quantum theory, the gauge transformation is implemented by

93: Instantons and Theta Vacua 574

a unitary operatorUk, and we should have

Uk|n〉=|n+k〉. (93.8)
On the other hand, the hamiltonian, which is built out of fieldstrengths,
must be invariant under time-independent gauge transformations:

UkHUk†=H. (93.9)
Inserting factors ofI=Uk†Ukon either side ofHin〈n′|H|n〉, and using
eqs. (93.8) and (93.9), we find

〈n′|H|n〉=〈n′+k|H|n+k〉. (93.10)
We conclude that〈n′|H|n〉depends only onn′−n. We can also note that
winding number is reversed by parity,P|n〉=|−n〉, and that the Yang-
Mills hamiltonian is parity invariant,PHP−^1 =H, to conclude similarly
that〈n′|H|n〉=〈−n′|H|−n〉. Thus〈n′|H|n〉depends only on|n′−n|.
The fact that〈n′|H|n〉depends only on|n′−n|tells us that the theta
vacua are still eigenstates ofH. Furthermore, their energies must be a
periodic, even function ofθ. Of course, the eigenvalues ofHshould scale
with the volume of spaceV. Then, on dimensional grounds, we have

H|θ〉=VΛ^4 QCDf(θ)|θ〉, (93.11)
where ΛQCD is the scale where the gauge coupling becomes strong. The
functionf(θ) must obeyf(θ+ 2π) =f(θ) andf(−θ) =f(θ). We expect
the minimum off(θ) to be atθ= 0.
We turn now to the solutions of the euclidean field equations. At eu-
clidean timex 4 =−T, we setAμ(x) = igU−(x)∂μU−†(x), whereU−(x)
has winding numbern−. Similarly, at euclidean timex 4 = +T, we set
Aμ(x) = giU+(x)∂μU+†(x), whereU+(x) has winding numbern+. At
|x|=R, for−T ≤x 4 ≤T, we set the boundary conditionAμ= 0. This
is equivalent toAμ=igU∂μU†with∂μU†= 0; we therefore setU(x) to a
constant matrix at|x|=R. We want to takeT andRto infinity at the
end of the calculation.
We have now specifiedU(x,x 4 ) on the cylindrical boundary of four-
dimensional spacetime shown in fig. (93.1). This boundary istopologically
a three-sphere. The winding number of the map on this three-sphere is
n+−n−. We see this by using eq. (93.3), and noting that the cylindrical wall
makes no contribution (because∂μU†= 0 there), the upper cap contributes
n+, and the lower cap contributes−n−; the sign is negative because the
orientation of the cap as part of the boundary is reversed from its original
orientation.

93: Instantons and Theta Vacua 575

R

4
−T

+T

x

Figure 93.1: The boundary in euclidean spacetime. We have a field con-
figuration with winding numbern−on the cap atx 4 =−T, and one with
winding numbern+on the cap atx 4 = +T. On the cylindrical surface at
|x|=R, the field vanishes.

Since we are interested in largeRandT, and since the shape of the
boundary should not matter in this limit, we instead consider the boundary
to be a three-sphere atρ≡(xμxμ)^1 /^2 =∞. On this boundary, we have a
mapU(ˆx), where ˆxμ=xμ/ρ; this map has winding numbern≡n+−n−.
Our first task will be to construct aBogomolny boundon the euclidean
action
S=^12

∫
d^4 xTr(FμνFμν) (93.12)
of a field that obeys the boundary condition

ρlim→∞Aμ(x) =giU(ˆx)∂μU†(ˆx), (93.13)
whereU(ˆx) is a map with winding numbern. The field strength is given
in terms of the vector potential by

Fμν=∂μAν−∂νAμ−ig[Aμ,Aν]. (93.14)
We begin by defining the polar anglesχandψ, and the azimuthal angle
φ, via

ˆxμ= (sinχsinψcosφ,sinχsinψsinφ,sinχcosψ,cosχ). (93.15)
(We useψrather thanθin order to avoid any possible confusion with the
vaccum angle.) Next we write the winding number in terms of these angles,

n=
− 1
24 π^2
∫π
0
dχ
∫π
0
dψ
∫ 2 π
0
dφ εαβγTr[(U∂αU†)(U∂βU†)(U∂γU†)], (93.16)
93: Instantons and Theta Vacua 576

whereα,β,γ run overχ,ψ,φ; ∂φ =∂/∂φ, etc.; andεχψφ = +1. Now
we write eq. (93.16) as a surface integral over a surface at infinity in four-
dimensional euclidean space,

n=
1
24 π^2
∫
dSμεμνστTr[(U∂νU†)(U∂σU†)(U∂τU†)], (93.17)
where∂μ=∂/∂xμ, andε^1234 = +1. (This implies thatερχψφ=−1, as can
be checked by computing the jacobian for this change of coordinates; that
is why the overall minus sign disappeared.) Now we use eq. (93.13) to write
the winding number in terms of the vector potential,

n=
ig^3
24 π^2
∫
dSμεμνστTr(AνAσAτ). (93.18)
Next, we will write this surface integral as a volume integral.
To do so, we first define theChern-Simons current,

JCSμ ≡ 2 εμνστTr(AνFστ+^23 igAνAσAτ). (93.19)
This current is not gauge invariant, but the relative coefficient of its two
terms has been chosen so that its divergenceisgauge invariant,

∂μJCSμ =εμνστTr(FμνFστ)
= 2 Tr(F ̃μνFμν), (93.20)
where
F ̃μν≡^12 εμνστFστ (93.21)

is thedual field strength.
On the surface at infinity, the vector potential is a gauge transformation
of zero, and so the field strengthFμν vanishes there. Thus we can use
eq. (93.19) to write eq. (93.18) as

n=
g^2
32 π^2
∫
dSμJCSμ. (93.22)
Using Gauss’s theorem, this becomes

n=
g^2
32 π^2
∫
d^4 x ∂μJCSμ. (93.23)
Finally, we use eq. (93.20) to get

n=
g^2
16 π^2
∫
d^4 xTr(F ̃μνFμν). (93.24)
93: Instantons and Theta Vacua 577

Thus we have expressed the winding number as a (four-dimensional) volume
integral of a gauge-invariant expression.
Now it is easy to construct a Bogomolny bound. We first note that
F ̃μνF ̃μν=FμνFμν, and hence

1
2 Tr(
F ̃μν±Fμν)^2 = Tr(FμνFμν)±Tr(F ̃μνFμν). (93.25)
The left-hand side of eq. (93.25) is nonnegative, and so we have
∫
d^4 xTr(FμνFμν)≥

∣∣
∣∣
∫
d^4 xTr(F ̃μνFμν)
∣∣
∣∣. (93.26)
The left-hand side of eq. (93.26) is twice the euclidean action, while the
right-hand side is, according to eq. (93.24), 16π^2 |n|/g^2. Thus we have

S≥ 8 π^2 |n|/g^2. (93.27)
Eq. (93.27) gives us the minimum value of the euclidean action for a solution
of the euclidean field equations that mediates between a vacuum configu-
ration with winding numbern−atx 4 =−∞and a vacuum configuration
with winding numbern+=n−+natx 4 = +∞.
From eq. (93.25) we see that we can saturate the bound in eq. (93.27) if
and only if
F ̃μν= (signn)Fμν. (93.28)

We can find an explicit solution of eq. (93.28) for a map with winding
numbern= 1; this solution is the instanton.
We take the map on the boundary to be the identity map,

U(ˆx) =
x 4 +i~x·~σ
ρ
=
(
cosχ+isinχcosψ isinχsinψ e−iφ
isinχsinψ e+iφ cosχ−isinχcosψ
)
, (93.29)
which hasn= 1. We then make the ansatz

Aμ(x) =gif(ρ)U(ˆx)∂μU†(ˆx), (93.30)
wheref(∞) = 1 (so that the solution obeys the boundary condition) and
f(0) = 0 (so thatAμis well defined atρ= 0). Using eq. (93.14), we find
that the field strength is

Fμν=gi
[
(∂μf)U∂νU†+f∂μU∂νU†+f^2 (U∂μU†)(U∂νU†)
−(μ↔ν)
]
. (93.31)

93: Instantons and Theta Vacua 578

Using (∂μU†)U=−U†∂μUin the third term, eq. (93.31) can be simplified
to
Fμν=gi

[
(∂μf)U∂νU†+f(1−f)∂μU∂νU†−(μ↔ν)
]
. (93.32)

In three-spherical coordinates, we have

∂= ˆρ∂ρ+ ˆχρ−^1 ∂χ+ψˆ(ρsinχ)−^1 ∂ψ+φˆ(ρsinχsinψ)−^1 ∂φ, (93.33)
where∂φ=∂/∂φ, etc., and ˆρis the same radial unit vector as ˆx. Note
thatfis a function ofρonly, whileUis a function of the angles only. We
therefore have

Fρχ=gif′ρ−^1 U∂χU†, (93.34)
Fψφ=gif(1−f)(ρ^2 sin^2 χsinψ)−^1 (∂ψU∂φU†−∂φU∂ψU†). (93.35)
Next we note that that eq. (93.21) impliesF ̃ρχ=−Fψφ(sinceερχψφ=−1),
and sinceF ̃μν =Fμν for the instanton solution, we haveFρχ =−Fψφ.
Thus the right-hand side of eq. (93.34) equals minus the right-hand side of
eq. (93.35). We then use separation of variables to concludethat

ρf′=cf(1−f), (93.36)
U∂χU†=−c−^1 (sin^2 χsinψ)−^1 (∂ψU∂φU†−∂φU∂ψU†), (93.37)
wherecis the separation constant. If we plug eq. (93.29) into eq. (93.37),
we find that it is satisfied ifc= 2. The solution of eq. (93.36) is then

f(ρ) =
ρ^2
ρ^2 +a^2
, (93.38)
wherea, thesize of the instanton, is a constant of integration. The instan-
ton solution is also parameterized by the location of its center; we have
used the spacetime origin, but translation invariance allows us to displace
it.
If we consider initial and final states whose winding numbersdiffer by
more than one, we can construct a mediating solution by patching together
instantons (or antiinstantons) whose centers are widely separated on the
scale set by their sizes. Each instanton (or antiinstanton)contributesS 1 =
8 π^2 /g^2 to the action, and so the minimum total action is|n+−n−|S 1.
To better understand the role of theθparameter, let us consider the
euclidean path integral, with the boundary condition that we start with a
state of winding numbern−atx 4 =−∞, and end with a state with winding

93: Instantons and Theta Vacua 579

numbern+atx 4 = +∞. The only field configurations that contribute are
those with winding numbern+−n−. We can therefore write

Zn+←n−(J) =
∫
DAn+−n−e−S+JA, (93.39)
whereJAis short for

∫
d^4 xTr(JμAμ), and the subscript on the field differ-
ential means that we integrate only over fields with that winding number.
We see thatZn+←n−(J) depends only onn+−n−, and not separately on
n+andn−. This in accord with our previous conclusion that〈n′|H|n〉
depends only onn′−n.
Suppose now that we are interested in starting with a particular theta
vacuum|θ〉, and ending with a (possibly different) theta vacuum|θ′〉. Then,
we see from eq. (93.7) that the corresponding path integral is

Zθ′←θ(J) =
∑
n−,n+
ei(n+θ
′−in−θ)
Zn+←n−(J). (93.40)
Letn+=n−+n, so thatn+θ′−n−θ=n−(θ′−θ) +nθ′. SinceZn+←n−(J)
depends only on n, n−appears in eq. (93.40) only through a factor of
ein−(θ
′−θ)

. Summing overn−then generatesδ(θ′−θ), which implies that
the value ofθis time indpendent. (Of course, we already knew this, because
θlabels energy eigenstates.) We now have

Zθ′←θ(J) =δ(θ′−θ)
∑
n
einθ
∫
DAne−S+JA. (93.41)
We can drop the delta function, and just define

Zθ(J)≡
∑
n
einθ
∫
DAne−S+JA. (93.42)
Next, we combine the sum overnand the integral overAninto an integral
over allA. To account for the factor ofeinθ, we use eq. (93.24); we get

Zθ(J) =
∫
DAexp
∫
d^4 xTr
[
−
1
2
FμνFμν+
ig^2 θ
16 π^2
F ̃μνFμν+JμAμ
]
. (93.43)

The vacuum angleθnow appears as the coefficient of an extra term in the
Yang-Mills lagrangian.
We can write the path integral in Minkowski space by settingx 4 =it.
The extra term contains one derivative with respect tox 4 , and thus picks
up a factor of−i. Also,ε^1234 = +1 butε^1230 =−1. Putting all this
together, we get

Zθ(J) =
∫
DAexpi
∫
d^4 xTr
[
−
1
2
FμνFμν−
g^2 θ
16 π^2
F ̃μνFμν+JμAμ
]
(93.44)
93: Instantons and Theta Vacua 580

in Minkowski space. We see that the extra term is gauge invariant, Lorentz
invariant, hermitian, and has a dimensionless coefficient. We therefore
could have included it when we first considered Yang-Mills theory. We did
not do so because this term is a total divergence; see eq. (93.20). We have
always dropped total divergences from the lagrangian, because they do not
affect the equations of motion or the Feynman rules. In this case, however,
the new term does change the quantum physics, as we have seen.We will
explore this in more detail in the next section.
So far, we have only discussed SU(2) gauge theory, without scalar or
fermion fields. What can we say more generally?
Adding scalar fields has no effect on our analysis. Changing from SU(2)
to another simple nonabelian group also has no effect; instanton solutions
always reside in an SU(2) subgroup. If the gauge group is U(1), there are no
instantons, and hence no vacuum angle. If the gauge group includes more
than one nonabelian factor, then there is an independent vacuum angle for
each of these factors.
On the other hand, adding fermions can significantly change the physics.
We take this up in the next section.

Reference Notes
Instantons are treated in more detail inColemanandWeinberg II.

Problems
93.1) Show that any 2×2 special unitary matrixUcan be written in the
formU =a 4 +i~a·~σ, wherea 4 and the three-vector~aare real, and
~a^2 +a^24 = 1.

93.2) Verify that a state of the form of eq. (93.7) is an eigenstate of any
hamiltonian with matrix elements of the form〈n′|H|n〉=f(n′−n).

93.3) The winding numbernfor a map from S^3 →S^3 is given by eq. (93.3),
whereU†U= 1. We will prove thatnis invariant under an infinites-
imal deformation ofU. Since any smooth deformation can be made
by compounding infinitesimal ones, this will prove thatnis invariant
under any smooth deformation.
a) Consider an infinitesimal deformation ofU,U→U+δU. Show
thatδU†=−U†δUU†, and hence thatδ(U∂kU†) =−U∂k(U†δU)U†.
b) Show that

δn=
− 3
24 π^2
∫
d^3 xεijkTr[(U∂iU†)(U∂jU†)δ(U∂kU†)]. (93.45)
93: Instantons and Theta Vacua 581

Plug in your result from part (a), and integrate∂kby parts. Show
that the resulting integrand vanishes. Hint: make repeateduse of
U∂iU†=−∂iUU†, and the antisymmetry ofεijk.
93.4) Show that ifUn(x) andUk(x) are maps from S^3 →S^3 with winding
numbersnandk, thenUn(x)Uk(x) is a map with winding number
n+k. Hint: consider smoothly deformingUn(x) to equal one for
x 3 <0. How shouldUk(x) be deformed?

93.5) Use eq. (93.16) to compute the winding number for the map given in
eq. (93.29), and for a generalization whereφis replaced bynφ.

93.6) Use eq. (93.16) to compute the winding number forUn, whereU is
the map given in eq. (93.29). Hint: first show thatU can be written
in the formU= exp[i~χ·~σ], where~χis a three-vector that you should
specify. Is your result in accord with the theorem of problem93.4?

94: Quarks and Theta Vacua 582

94 Quarks and Theta Vacua (77, 83, 93)
Prerequisite: 77, 83, 93
Consider quantum chromodynamics with one flavor of masslessquark, rep-
resented by a Dirac field Ψ in the fundamental representationof the gauge
group SU(3). The path integral is

Z=
∫
DADΨDΨ expi
∫
d^4 x
[
iΨ /DΨ−
1
4
FaμνFμνa −
g^2 θ
32 π^2
F ̃aμνFμνa
]
; (94.1)
for the sake of brevity, we have not written the source terms explicitly.
In addition to the SU(3) gauge symmetry, there is a U(1)V×U(1)A
global symmetry of the quark action. However, the U(1)A symmetry is
anomalous. As we saw in section 77, under a U(1)Atransformation

Ψ→e−iαγ^5 Ψ, (94.2)
Ψ→Ψe−iαγ^5 , (94.3)
the integration measure picks up a phase factor,

DΨDΨ→exp
[
−i
∫
d^4 x
g^2 α
16 π^2
F ̃aμνFμνa
]
DΨDΨ. (94.4)
Using this in eq. (94.1), we see that the effect of a U(1)Atransformation is to
change the value of the theta anglefromθtoθ+2α. Since the value ofθcan
be changed by making a U(1)Atransformation (which is simply a change of
the dummy integration variable in the path integral), we must conclude that
Zdoes not depend onθ. Apparently (and surprisingly), adding a massless
quark has turned the theta angle into a physically irrelevant, unobservable
parameter.
How do we reconcile this with our analysis in the previous section,
where we concluded that instanton-mediated tunneling amplitudes make
the vacuum energy density depend onθ? The answer is that when we
perform the integral over the quark field in eq. (94.1), we geta functional
determinant; the path integral becomes

Z=
∫
DAdet(iD/)eiSeinθ, (94.5)
whereSis the Yang-Mills action andnis the winding number. We see from
eq. (94.5) thatZ would be independent ofθif gauge fields with nonzero
winding number did not contribute. This will be the case if det(iD/) van-
ishes for gauge fields withn 6 = 0. We conclude thatiD/ must have a zero

94: Quarks and Theta Vacua 583

eigenvalue orzero modewhenever the gauge field has nonzero winding num-
ber. This rendersZindependent ofθ.
Now consider adding a mass term for the quark. If we write the Dirac
field Ψ in terms of two left-handed Weyl fieldsχandξ,

Ψ =
(
χ
ξ†
)
, (94.6)
the mass term reads

Lmass=−mχξ−m∗ξ†χ†. (94.7)
We have allowedmto be complex: m=|m|eiφ. In terms of Ψ, eq. (94.7)
can be written as
Lmass=−|m|Ψe−iφγ^5 Ψ. (94.8)

A U(1)A transformation changes φ toφ+ 2α. Sinceθ simultaneously
changes toθ+ 2α, we see thatφ−θ, or equivalentlyme−iθ, is unchanged.
Thus, the path integral can (and does) depend onme−iθ, but not onmand
θseparately.
With more quark fields, the mass term isL=−Mijχiξj+h.c.; a U(1)A
transformation changes the phase of everyχiandξibyeiα, and so every
matrix element ofMpicks up a factor ofe^2 iα. Simultaneously,θchanges
toθ+ 2Nα, whereNis the number of quark fields. Thus (detM)e−iθis
invariant under a U(1)Atransformation.
To understand the effects of the theta angle on hadronic physics, we
turn to the effective lagranagian (for the case of two light flavors) that we
developed in section 83,

L=−^14 fπ^2 Tr∂μU†∂μU+v^3 Tr(MU+M†U†)
+iN/∂N−mNN(U†PL+UPR)N
−^12 (gA−1)iNγμ(U∂μU†PL+U†∂μUPR)N
−c 1 N(MPL+M†PR)N−c 2 N(U†M†U†PL+UMUPR)N
−c 3 Tr(MU+M†U†)N(U†PL+UPR)N
−c 4 Tr(MU−M†U†)N(U†PL−UPR)N , (94.9)
whereUis a 2×2 special unitary matrix field representing the pions,Nis
the field for the nucleon doublet,

M=
(
mu 0
0 md
)
e−iθ/^2 (94.10)
is the quark mass matrix,v^3 is the value of the quark condensate, andgA
andciare numerical constants. (The terms in the last three lines were
introduced in problem 83.8.)

94: Quarks and Theta Vacua 584

For the case ofθ= 0, the potential
V(U) =−v^3 TrMU+ h.c. (94.11)
is minimized byU=I, and we can expand about this point in powers of the
pion fields, as we did in section 83. However, for nonzeroθ, the minimum
ofV(U) occurs atU =U 0 , whereU 0 is diagonal (becauseMis) and has
unit determinant (becauseU is required to have unit determinant). We
can therefore write

U 0 =
(
e+iφ 0
0 e−iφ
)
. (94.12)

We determineφby minimizing

V(U 0 ) =− 2 v^3
[
mucos(φ−^12 θ) +mdcos(φ+^12 θ)
]
; (94.13)
the result is
tanφ=
mu−md
mu+md

tan(^12 θ). (94.14)
As we will see shortly, experimental results require the value of|θ|to be less
than 10−^9 ; therefore, we can work to first order in an expansion in powers
ofθ. Forθ≪1, eqs. (94.12) and (94.14) can be written in the elegant form

MU 0 =M 0 −iθmI ̃ +O(θ^2 ), (94.15)
where

M 0 =
(
mu 0
0 md
)
(94.16)
is the quark mass matrix withθset to zero,Iis the identity matrix, and

m ̃=
mumd
mu+md
(94.17)
is the reduced mass of the up and down quarks.
We can now expand in powers of the pion fields. Though it is not at all
obvious, it turns out that the most convenient way to define the pion fields
is by writing
U(x) =u 0 u^2 (x)u 0 , (94.18)

whereu^20 =U 0 andu(x) = exp[iπa(x)Ta/fπ]. We also defineU ̃(x) =u^2 (x),
and a new nucleon fieldNvia

N= (u 0 uPL+u† 0 u†PR)N. (94.19)
94: Quarks and Theta Vacua 585

Substituting eqs. (94.18) and (94.19) into eq. (94.9), and usingu 0 Mu 0 =
MU 0 (which follows becauseu 0 andMare both diagonal, and hence com-
mute), we ultimately get

L=−^14 fπ^2 Tr∂μU ̃†∂μU ̃+v^3 Tr[(MU 0 )U ̃+ (MU 0 )†U ̃†]
+iN∂/N −mNNN+N/vN −gAN/aγ 5 N
−^12 c+N[u(MU 0 )u+u†(MU 0 )†u†]N
+^12 c−N[u(MU 0 )u−u†(MU 0 )†u†]γ 5 N
−c 3 Tr[(MU 0 )U ̃+ (MU 0 )†U ̃†]NN
+c 4 Tr[(MU 0 )U ̃−(MU 0 )†U ̃†]Nγ 5 N, (94.20)
wherevμ=^12 i[u†(∂μu) +u(∂μu†)],aμ=^12 i[u†(∂μu)−u(∂μu†)], andc±=
c 1 ±c 2. Eq. (94.20) is exactly what we found in section 83, except that the
quark mass matrixMhas been replaced everywhere byMU 0.
We can now use eq. (94.15) to get theO(θ) contributions toL. Using
the fact that Tr(U ̃−U ̃†) vanishes in the case of two light flavors, we find

Lθ=−iθm ̃
[
−^12 c+N(U ̃−U ̃†)N+^12 c−N(U ̃+U ̃†)γ 5 N
+c 4 Tr(U ̃+U ̃†)Nγ 5 N
]
. (94.21)

Expanding in powers of the pion fields yields

Lθ=−iθm ̃(c−+4c 4 )Nγ 5 N −(θc+m/f ̃ π)πaNσaN+... , (94.22)
where we usedTa =^12 σa. We can eliminate the first term with a field
redefinition of the formN →e−iαγ^5 N. This generates some new terms
in eq. (94.20), but all have at least two factors of quark masses, and hence
can be neglected. The second term in eq. (94.22) provides a pion-nucleon
coupling that violates both parityP and time-reversal T (equivalently,
CP).
The value of c+can be fixed by baryon mass differences. Thec+
term in eq. (94.20) makes a contribution ofc+(mu−md) to the proton-
neutron mass difference, mp−mn = − 1 .3 MeV. Using mu = 1.7 MeV
andmd = 3.9 MeV yields c+ = 0.6. However, there is a comparable
electromagnetic contribution to the proton-neutron mass difference. We
get a better estimate from the masses of baryons with strange quarks,
c+(ms−^12 mu−^12 md) =mΞ 0 −mΣ 0 = 122 MeV; usingms= 76 MeV yields
c+= 1.7. (All these values assume theMS renormalization scheme with
μ= 2 GeV.)
For comparison with the interaction of eq. (94.22), the dominant (Pand
CPconserving) pion-nucleon interaction comes from the last term in the

94: Quarks and Theta Vacua 586

π+ π+
γ
n p n
π+ π+
γ
n p n
Figure 94.1: Diagrams contributing to the electric dipole moment of the
neutron that are enhanced by a chiral log. TheCP violating vertex is
denoted with a cross.

second line of eq. (94.20), and is

LπNN= (gA/fπ)∂μπaNTaγμγ 5 N, (94.23)
wheregA= 1.27. As we did in section 83, we can integrate by parts to put
the derivative on the nucleon fields, and then (for on-shell nucleons) use
the Dirac equation to get

LπNN=−i(gAmN/fπ)πaNσaγ 5 N. (94.24)
The strongest limit on aCPviolating pion-nucleon coupling comes from
measurements of the electric dipole moment of the neutron. The Feynman
diagrams of fig. (94.1) contribute to an ampitude of the form

T=− 2 iD(q^2 )ε∗μ(q)us′(p′)Sμνqνiγ 5 us(p), (94.25)
whereq=p′−p. In theq→0 limit, this corresponds to a term in the
effective lagrangian of

L=D(0)FμνnSμνiγ 5 n , (94.26)
wherenis the neutron field; see section 64. If the factor ofiγ 5 was absent,
this would represent a contribution ofD(0) to the magnetic dipole moment
of the neutron. To account for the factor ofiγ 5 , we use

Sμνiγ 5 =−^12 εμνρσSρσ (94.27)
to see that eq. (94.26) is equivalent to

L=−D(0)F ̃μνnSμνn , (94.28)
whereF ̃μν=^12 εμνρσFρσis the dual field strength. SinceB ̃=−E, eq. (94.26)
represents a contribution ofD(0) to theelectric dipole moment of the
neutrondn.

94: Quarks and Theta Vacua 587

p
(^) q

p
l+q/2 l−q/2
l+(p+p )/2
Figure 94.2: Momentum flow in the diagrams of fig. (94.1).
The salient feature of the diagrams shown in fig. (94.1) is that the pho-
ton line attaches to the pion line. These diagrams are enhanced by achiral
logln(Λ^2 /m^2 π)∼ 4 .2, where Λ∼ 4 πfπis the ultraviolet cutoff in the effec-
tive theory. No other contributing diagrams have this enhancement; it is an
infrared effect, due to the light pion. Of course, 4.2 is not animpressively
large number, and so we cannot be certain that the remaining contribu-
tions are not significant. These contributions depend on coefficients in the
effective lagrangian that are not well determined by other experimental
results.
Using
πaσa=

(
π^0
√
2 π+
√
2 π− −π^0
)
, (94.29)
we can write the charged-pion terms in eqs. (94.24) and (94.21) as

LπNN=−i
√
2(gAmN/fπ)(π+pγ 5 n+π−nγ 5 p), (94.30)
LθπNN=−
√
2(θc+m/f ̃ π)(π+pn+π−np). (94.31)
From these we read off the pion-nucleon vertex factors. We label the in-
ternal momenta as shown in fig. (94.2); for smallq,ℓis a pion momentum
that should be cut off at Λ∼ 4 πfπ. Because the terms of interest have a
chiral log produced by an infrared divergence at smallℓ, we can treatℓas
much less thanpandp′. Thus the internal proton is nearly on-shell, which
justifies the use of eq. (94.24) for theCPconserving interaction.
The diagrams of fig. (94.1) yield an amplitude of

iT =
(
1
i
) 3
(ie)(
√
2 gAmN/fπ)(−i
√
2 θc+m/f ̃ π)ε∗μ
∫Λ
0
d^4 ℓ
(2π)^4
×
(2ℓμ)u′[(−/ℓ−p/ ̄+mN)γ 5 +γ 5 (−/ℓ−p/ ̄+mN)]u
((ℓ+ ̄p)^2 +m^2 N)((ℓ+^12 q)^2 +m^2 π)((ℓ−^12 q)^2 +m^2 π)
, (94.32)
94: Quarks and Theta Vacua 588

where ̄p=^12 (p′+p). Using{γμ,γ 5 }= 0, the spinor factors in the numerator
simplify to
u′[...]u= 2mNu′γ 5 u. (94.33)

From the spinor properties established in section 38, it is easy to check that
u′γ 5 uvanishes whenp′=p; thusu′γ 5 umust beO(q), and so we can set
q= 0 everywhere else. Also, takingℓ≪p, we can set (ℓ+ ̄p)^2 +m^2 N= 2p·ℓ
in the denominator of eq. (94.32). We now have

T = 4(eθgAc+mm ̃^2 N/fπ^2 )ε∗μ
∫Λ
0
d^4 ℓ
(2π)^4
(2ℓμ)u′γ 5 u
(2p·ℓ)(ℓ^2 +m^2 π)^2
. (94.34)
Integrating over the direction ofℓresults in

ℓμ
p·ℓ
→
pμ
p^2
=−
pμ
m^2 N
. (94.35)
Next we use the Gordon identity (see problem 38.4)

pμu′γ 5 u=u′Sμνqνiγ 5 u+O(q^2 ), (94.36)
which verifies thatu′γ 5 uis linear inq. We now have

T =−4(eθgAc+m/f ̃ π^2 )ε∗μu′Sμνqνiγ 5 u
∫Λ
0
d^4 ℓ
(2π)^4
1
(ℓ^2 +m^2 π)^2
. (94.37)
In the limitmπ→0, the integral diverges at smallℓ, generating a chiral
log. This infrared divergence can only arise from diagrams with two pion
propagators, which is why it appears only if the photon is attached to the
pion.
After a Wick rotation, the integral evaluates to (i/ 16 π^2 ) ln(Λ^2 /m^2 π).
Comparing with eq. (94.25), we see that the electric dipole moment of the
neutron is

dn=
eθgAc+m ̃
8 π^2 fπ^2
[
ln(Λ^2 /m^2 π) +O(1)
]
. (94.38)

Putting in numbers (gA= 1.27,c+= 1.7, ̃m= 1.2 MeV), we find

dn= 3. 2 × 10 −^16 θ ecm. (94.39)
The experimental upper limit is|dn|< 6. 3 × 10 −^26 ecm, and so we must
have|θ|< 2 × 10 −^10.
Such a small value for a fundamental parameter cries out for an ex-
planation; this is thestrong CP problem. Several solutions have been pro-
posed. (1) The up quark mass may actually be zero, since a massless quark
rendersθunobservable (and effectively zero). This requires higher-order

94: Quarks and Theta Vacua 589

corrections in the quark masses to account for the masses of the pseudo-
goldstone bosons. (2) The fundamental lagrangian may beCPinvariant,
and the observedCP violation in weak interactions due to spontaneous
breaking ofCPsymmetry. (3) The theta parameter may be promoted to
a field, theaxion, which would minimize its energy by rolling toθ= 0; see
problem 94.2. All of these solutions have interesting physical consequences.

Reference Notes
Quarks and theta vacua are discussed inColeman,Ramond II, andWein-
berg II.

Problems
94.1) Carry out the field redefinition discussed after eq. (94.22), and verify
that all new terms generated in the lagrangian are suppressed by at
least two powers of quark masses.

94.2) Consider adding to the Standard Model a massless quark, represented
by a pair of Weyl fermionsχandξin the 3 and3 representations
of SU(3). Also add a complex scalar Φ in the singlet representa-
tion. Assume that these fields have a Yukawa interaction of the form
LYuk=yΦχξ+ h.c., whereyis the Yukawa coupling constant. As-
sume that the scalar potentialV(Φ) depends only on Φ†Φ.
a) Show that the lagrangian is invariant under aPeccei-Quinn trans-
formation χ→ eiαχ,ξ →eiαξ, Φ → e−^2 iαΦ, all other fields un-
changed.
b) Show that this global U(1)PQ symmetry is anomalous, and that
θ→θ+ 2αunder a U(1)PQtransformation.
c) Suppose thatV(Φ) has its minimum at|Φ|=f/

√
2, withf 6 = 0.
Show that this gives a mass to the quark we introduced.
d) Write Φ = 2−^1 /^2 (f+ρ)eia/f, whereρandaare fields. Argue that,
in eq. (94.10), we should replaceθwithθ+a/f, and add to eq. (94.9)
a kinetic term−^12 ∂μa∂μafor theafield.
d) Show that the minimum ofV(U), defined in eq. (94.11), is atU=I
anda=−fθ. Show thatPandCPare conserved at this minimum.
e) The particle corresponding to theafield is theaxion; compute its
mass, assumingf≫fπ.
f) Note that iffis large, the extra quark becomes very heavy, and
the axion becomes very light. Show that couplings of the axion to
the hadrons are all suppressed by a factor of 1/f.
95: Supersymmetry 590

95 Supersymmetry (69)
Prerequisite: 69
Supersymmetryis a continuous symmetry that mixes up bosonic and fer-
mionic degrees of freedom. A supersymmetric theory (in fourspacetime
dimensions) has a set ofsuperchargesQaA, whereais a left-handed spinor
index, andAis an internal index that runs from 1 toN, where the al-
lowed values ofN are 1, 2, and 4. The supercharges can be obtained as
integrals overd^3 xof the time component of asupercurrent. The supercur-
rent is found via the Noether procedure, once we have identified the set of
supersymmetry transformations that leaves the action invariant.
The superchargesQaAand their hermitian conjugatesQ†aA ̇ , together
with the generators of the Poincare groupPμandMμν, obey asupersym-
metry algebra

[QaA,Pμ] = 0, (95.1)
[Q†aA ̇ ,Pμ] = 0, (95.2)
[QaA,Mμν] = (SμνL )acQcA, (95.3)
[Q†aA ̇ ,Mμν] = (SμνR )a ̇c ̇Q†cA ̇ , (95.4)
{QaA,QbB}=ZABεab, (95.5)
{QaA,Q†aB ̇ }=− 2 δABσμaa ̇Pμ. (95.6)
Eqs. (95.1) and (95.2) simply say that the supercharges are conserved, and
eqs. (95.3) and (95.4) simply say that their spinor indices are indeed spinor
indices. In eq. (95.5),ZAB=−ZBAmust commute withQaA,Pμ, andMμν,
and so represents acentral chargein the supersymmetry algebra. We will
be concerned only with the case ofN = 1 supersymmetry: the indexA
then takes on only one value (and so can be dropped), andZAB= 0.
N = 1 supersymmetric theories are most easily formulated insuper-
space, where we augment the usual spacetime coordinatexμwith an anti-
commuting left-handed spinor coordinateθaand its right-handed complex
conjugateθ∗a ̇. We definesuperfieldsΦ(x,θ,θ∗) that are functions of all these
coordinates.
The energy-momentum vector generates translations of the usual space-
time coordinatexμin the usual way,

[Φ(x,θ,θ∗),Pμ] =−i∂μΦ(x,θ,θ∗). (95.7)
By analogy, we would expect

[Φ(x,θ,θ∗),Qa] =−iQaΦ(x,θ,θ∗), (95.8)
95: Supersymmetry 591

[Φ(x,θ,θ∗),Q†a ̇] =−iQ∗a ̇Φ(x,θ,θ∗), (95.9)
whereQa andQ∗a ̇ are appropriate differential operators. To figure out
what they should be, we first introduce the anticommuting derivatives∂a≡
∂/∂θaand∂a∗ ̇ ≡∂/∂θ∗a ̇, which obey∂aθc=δacand∂a∗ ̇θ∗c ̇=δa ̇c ̇. Note,
however, that complex conjugation should reverse the orderof a product
of Grassmann variables, in order to maintain consistency with hermitian
conjugation. Then we haveδac= (∂aθc)∗=θ∗c ̇(∂a)∗=−(∂a)∗θ∗c ̇, which
implies
(∂a)∗=−∂∗a ̇. (95.10)

Thus, our first guess for the differential operators in eqs. (95.8) and (95.9)
is Qa =∂a andQ∗a ̇ =−∂a∗ ̇. However, this choice is inconsistent with
{Qa,Q†a ̇}=− 2 σμaa ̇Pμ.
An alternative that avoids this pitfall is
Qa= +∂a+iσμac ̇θ∗c ̇∂μ, (95.11)

Q∗a ̇ =−∂a∗ ̇− iθcσμca ̇∂μ. (95.12)
These obey the anticommutation relations

{Qa,Qb}={Q∗a ̇,Q∗b ̇}= 0, (95.13)
{Qa,Q∗a ̇}=− 2 iσμaa ̇∂μ. (95.14)
It is straightforward to check that eqs. (95.5–95.12) are now mutually com-
patible. In particular, the Jacobi identity

{[Φ,Q],Q†}+{[Φ,Q†],Q}−[Φ,{Q,Q†}] = 0 (95.15)
is satisfied.
Next we introduce thesupercovariant derivatives

Da= +∂a−iσaμc ̇θ∗c ̇∂μ, (95.16)
Da∗ ̇ =−∂a∗ ̇+ iθcσμca ̇∂μ. (95.17)
These obey
{Da,Db}={D∗a ̇,D∗b ̇}= 0, (95.18)
{Da,Da∗ ̇}= 2iσμaa ̇∂μ, (95.19)
{Da,Qb}={Da,Q∗ ̇b}={Da∗ ̇,Qb}={Da∗ ̇,Q∗b ̇}= 0. (95.20)

Because of eq. (95.20), we could impose the conditionDaΦ = 0 orDa∗ ̇Φ = 0
on a superfield, and this condition would be preserved by the supersymme-
try transformations of eqs. (95.8) and (95.9). A superfield that obeys

D∗a ̇Φ(x,θ,θ∗) = 0 (95.21)
95: Supersymmetry 592

is aleft-handed chiral superfield. Its hermitian conjugate Φ†(x,θ,θ∗) obeys

DaΦ†(x,θ,θ∗) = 0, (95.22)
and is aright-handed chiral superfield.
We can solve eq. (95.21) by introducing

yμ=xμ−iθcσμcc ̇θ∗c ̇, (95.23)
and noting that
D∗a ̇θa= 0 and D∗a ̇yμ= 0. (95.24)

(When verifyingD∗a ̇yμ = 0, remember that there is a minus sign from
pulling the∂a∗ ̇ throughθc.) Thus, any superfield Φ(y,θ) that is a function
ofyandθonly is a left-handed chiral superfield.
We can expand Φ(y,θ) in powers ofθ; becauseθis an anticommuting
variable with a two-valued index, we haveθaθbθc= 0, and so the expansion
terminates after the quadratic term. We thus have

Φ(y,θ) =A(y) +
√
2 θψ(y) +θθF(y), (95.25)
whereA(y) andF(y) are complex scalar fields,ψa(y) is a left-handed Weyl
field, and we have used our standard index-suppression conventions:θψ=
θaψaandθθ=θaθa. The factor of root-two is conventional.
We can now substitute in eq. (95.23), and continue to expand in powers
ofθandθ∗. Making use of the spinor identities

θaθb= +^12 θθεab, θaθb=−^12 θθεab, (95.26)
θa∗ ̇θ∗ ̇b=−^12 θ∗θ∗εa ̇b ̇, θ∗a ̇θ∗
b ̇
= +^12 θ∗θ∗εa ̇
̇b
, (95.27)
whereθθ=θaθaandθ∗θ∗= (θθ)∗=θ∗a ̇θ∗a ̇, along with the Fierz identity

(θσμθ∗)(θσνθ∗) =−^12 θθθ∗θ∗gμν, (95.28)
we find

Φ(x,θ,θ∗) =A(x) +
√
2 θψ(x) +θθF(x)−i(θσμθ∗)∂μA(x)
−√^12 iθθθ∗σ ̄μ∂μψ(x) +^14 θθθ∗θ∗∂^2 A(x). (95.29)
Let us investigate the properties of a left-handed chiral superfield under
a supersymmetry transformation, given by eqs. (95.8) and (95.9). It is
easiest to use theyandθcoordinates, since

Qaθb=δab, Qayμ= 0,
Q∗a ̇θb= 0, Q∗a ̇yμ=− 2 iθcσμca ̇. (95.30)
95: Supersymmetry 593

We thus have

QaΦ(y,θ) =∂aΦ(y,θ)
=
√
2 ψa(y) + 2θaF(y), (95.31)
Q∗a ̇Φ(y,θ) =− 2 iθcσμca ̇∂μΦ(y,θ)
=− 2 iθcσμca ̇∂μA(y) +i
√
2 θθ∂μψc(y)σμca ̇, (95.32)
where∂μis with respect toy; we used eq. (95.26) to get the last line. We
can now find the supersymmetry transformations of the component fields
A,ψ, andFby matching powers ofθon each side of eqs. (95.8) and (95.9).
Remembering that theQandQ†operators anticommute withθandθ∗, we
get

[A,Qa] =−i
√
2 ψa, [A,Q†a ̇] = 0, (95.33)
{ψc,Qa}=−i
√
2 εacF , {ψc,Q†a ̇}=−
√
2 σcμa ̇∂μA , (95.34)
[F,Qa] = 0, [F,Q†a ̇] =
√
2 ∂μψcσμca ̇, (95.35)
where all component fields have spacetime argumenty. However, y is
arbitrary, and so we are free to replace it withx.
Eq. (95.35) is the most important: it tells us that the supersymmetry
transformation of theF field is a total derivative. Therefore,

∫
d^4 xF(x)
is invariant under a supersymmetry transformation, and hence could be a
term in the action of a supersymmetric theory.
The product of two left-handed chiral superfields is anotherleft-handed
chiral superfield; this is obvious from eq. (95.25), and the fact that the
θexpansion always terminates with the quadratic term. For two chiral
superfields Φ 1 (y,θ) and Φ 2 (y,θ), we have

Φ 1 Φ 2 =A 1 A 2 +
√
2 θ(A 1 ψ 2 +A 2 ψ 1 ) +θθ(A 1 F 2 +A 2 F 1 −ψ 1 ψ 2 ). (95.36)
More generally, given a set of left-handed chiral superfields Φi, we can
consider a function of themW(Φ); this function is itself a left-handed chiral
superfield. ItsFterm (the coefficient ofθθ) is

W(Φ)
∣∣
∣F=
∂W(A)
∂Ai
Fi−
1
2
∂^2 W(A)
∂Ai∂Aj
ψiψj, (95.37)
where repeated indices are summed. The spacetime integral of this term
(like the spacetime integral of anyFterm) is invariant under supersymme-
try, and hence could be a term in the action of a supersymmetric theory.
In this case, the functionW(Φ) is called thesuperpotential.

95: Supersymmetry 594

We still need kinetic terms. To get them, we first investigatethe prop-
erties of avector superfield. A vector superfieldV(x,θ,θ∗) is hermitian,

[V(x,θ,θ∗)]†=V(x,θ,θ∗), (95.38)
but is not subject to any other constraint. Its component expansion is

V(x,θ,θ∗) =C(x) +θχ(x) +θ∗χ†(x) +θθM(x) +θ∗θ∗M†(x)
+θσμθ∗vμ(x) +θθθ∗λ†(x) +θ∗θ∗θλ(x)
+^12 θθθ∗θ∗D(x), (95.39)
whereCandDare real scalar fields,Mis a complex scalar field,χandλ
are left-handed Weyl fields, andvμis a real vector field.
Following the analysis that led to eq. (95.35), we find

[D,Qa] =−σaμc ̇∂μλ†c ̇, [D,Q†a ̇] = +∂μλcσcμa ̇. (95.40)
We see that the supersymmetry transformation of theDcomponent of a
vector superfield is a total derivative. Therefore,

∫
d^4 xD(x) is invariant
under a supersymmetry transformation, and hence could be a term in the
action of a supersymmetric theory.
Consider the product of a left-handed chiral superfield Φ(x,θ,θ∗), as
given by eq. (95.29), and its hermitian conjugate

Φ†(x,θ,θ∗) =A(x) +
√
2 θ∗ψ†(x) +θ∗θ∗F†(x) +i(θσμθ∗)∂μA†(x)
+√^12 iθ∗θ∗∂μψ†(x) ̄σμθ+^14 θθθ∗θ∗∂^2 A†(x). (95.41)
The product Φ†Φ is obviously hermitian, and so is a vector superfield.
After considerable use of eqs. (95.26–95.28), we find that theDterm (the
coefficient ofθθθ∗θ∗) of this vector superfield is

Φ†Φ
∣∣
∣D=−^12 ∂μA†∂μA+^14 A∂^2 A†+^14 A†∂^2 A
+^12 iψ†σ ̄μ∂μψ−^12 i∂μψ†σ ̄μψ
+F†F. (95.42)
The spacetime integral of this term (like the spacetime integral of anyD
term) is invariant under supersymmetry, and hence could be aterm in the
action of a supersymmetric theory. After some integrationsby parts, and
dropping total divergences, we find

Φ†Φ
∣∣
∣D=−∂μA†∂μA+iψ†σ ̄μ∂μψ+F†F. (95.43)
We see that we have standard kinetic terms for the complex scalar fieldA
and the left-handed Weyl fieldψ. We also have a term with no derivatives

95: Supersymmetry 595

for the complex scalar fieldF. TheF field is therefore called anauxiliary
field.
If we consider a set of left-handed chiral superfields Φi, we get a hermi-
tian, supersymmetric action if we take as the lagrangian

L= Φ†iΦi
∣∣
∣D+
(
W(Φ)
∣∣
∣F+ h.c.
)
, (95.44)
where the index in the first term is summed. SinceFiappears only quadrat-
ically and without derivatives, we can easily perform the path integral over
it. The result is equivalent to solving the classical equation of motion for
Fi,
∂L
∂Fi
=Fi†+

∂W(A)
∂Ai
= 0, (95.45)
and substituting the solution back into the lagrangian; theresult is

L=−∂μA†i∂μAi+iψi†σ ̄μ∂μψi
−
∣∣
∣∣∂W(A)
∂Ai
∣∣
∣∣
2
−
1
2
[
∂^2 W(A)
∂Ai∂Aj
ψiψj+ h.c.
]
, (95.46)
where the indices are summed in each term.
As an example, let us consider a single left-handed chiral superfield,
with superpotential
W(A) =^12 mA^2 +^16 gA^3. (95.47)

This is theWess-Zumino model. The scalar potential is

V(A) =|∂W/∂A|^2
=m^2 A†A+^12 gm(A†A^2 +A†^2 A) +^14 g^2 (A†A)^2. (95.48)
We see that the scalar has massm. The last term in eq. (95.46) becomes

Lmass+Yuk=−^12 mψψ−^12 gAψψ+ h.c.. (95.49)
We see that the fermion also has massm, and a Yukawa interaction with
the scalar. The Yukawa couping is related (by supersymmetry) to the cubic
and quartic self-interactions of the scalar.
Next we would like to introduce gauge fields. Recall that the vector
superfieldV(x,θ,θ∗) has among its components a real vector fieldvμ(x)
that could be identified as an abelian gauge field. (Later we will add an
adjoint index to the superfield in order to get a nonabelian gauge field.)
We need to generalize the notion of a gauge transformation tosuper-
fields. We begin by noting that if Ξ is a left-handed chiral superfield, then
i(Ξ†−Ξ) is a vector superfield. We then define asupergauge transformation

V →V+i(Ξ†−Ξ). (95.50)
95: Supersymmetry 596

We will attempt to construct actions that are invariant under eq. (95.50).
Following the pattern of eqs. (95.29) and (95.41), we write

Ξ(x,θ,θ∗) =B(x) +θξ(x) +θθG(x)
−i(θσμθ∗)∂μB(x) +... , (95.51)
Ξ†(x,θ,θ∗) =B†(x) +θ∗ξ†(x) +θ∗θ∗G†(x)
+i(θσμθ∗)∂μB†(x) +.... (95.52)
If we setB=^12 (b+ia), whereaandbare real scalar fields, we find

i(Ξ†−Ξ) =a−iθξ+iθ∗ξ†−iθθG+iθ∗θ∗G†−(θσμθ∗)∂μb+... .(95.53)
From eq. (95.39), we see that the supergauge transformationof eq. (95.50)
results in

C→C+a ,
χ→χ−iξ ,
M→M−iG ,
vμ→vμ−∂μb. (95.54)
The last of these is the usual abelian gauge transformation.The first three
allow us togauge awaytheC,χ, andMcomponents of a vector superfield.
That is, we can make a supergauge transformation witha=−C,ξ=−iχ
andG=−iM; in this gauge, known asWess-Zumino gauge, the vector
superfield becomes

V = (θσμθ∗)vμ+θθθ∗λ†+θ∗θ∗θλ+^12 θθθ∗θ∗D. (95.55)
Note that we still have the freedom to make the supergauge transformation
of eq. (95.50) withB(x) =^12 b(x), and that this still implements the ordinary
abelian gauge transformation of eq. (95.54).
Now consider a left-handed chiral superfield Φ that has charge +1 under
a U(1) gauge group. We take the kinetic term for Φ to be

Lkin= Φ†e−^2 gVΦ
∣∣
∣
D
, (95.56)
wheregis the gauge coupling. The vector superfield Φ†e−^2 gVΦ is clearly
invariant under the supergauge transformation

Φ→e−^2 igΞΦ, (95.57)
Φ†→Φ†e+2igΞ
†
, (95.58)
V →V +i(Ξ†−Ξ). (95.59)
95: Supersymmetry 597

Let us evaluate eq. (95.56) in Wess-Zumino gauge, where we have
V^2 =−^12 θθθ∗θ∗vμvμ, (95.60)
V^3 = 0. (95.61)
The exponential factor in eq. (95.56) becomes

e−^2 gV = 1− 2 g(θσμθ∗)vμ− 2 gθθθ∗λ†− 2 gθ∗θ∗θλ
−θθθ∗θ∗(gD+g^2 vμvμ). (95.62)
The relevant terms in Φ†Φ are

Φ†Φ =A†A+
√
2 θ∗ψ†A+
√
2 θψA†
+ (θσμθ∗)(ψ†σ ̄μψ−iA†∂μA+iA∂μA†)
+...+θθθ∗θ∗(Φ†Φ)D, (95.63)
where we used 2(θ∗ψ†)(θψ) = (θσμθ∗)(ψ†σ ̄μψ) to get the first term in the
second line, and (Φ†Φ)Dis given by eq. (95.42).
Combining eqs. (95.62) and (95.63), taking theDterm, and performing
the same integrations by parts that led to eq. (95.43), we find

Φ†e−^2 gVΦ
∣∣
∣
D
=−(DμA)†DμA+iψ† ̄σμDμψ+F†F
+
√
2 gψ†λ†A+
√
2 gA†λψ−gA†DA , (95.64)
whereDμ=∂μ−igvμis the usual gauge covariant derivative acting on field
of charge +1.
We still need a kinetic term for the vector superfield. To get it, we first
introduce a superfield that carries a left-handed spinor index,

Wa≡^14 D∗a ̇D∗a ̇DaV. (95.65)
Since the two components of D∗ anticommute, we have D∗a ̇Db∗ ̇D∗c ̇ = 0.
ThusWa obeysDa∗ ̇Wa = 0, and is therefore a left-handed chiral super-
field. Furthermore,Wais invariant under the supergauge transformation
of eq. (95.50). To see this, we first note thatDa∗ ̇D∗a ̇Daannihilates Ξ†(be-
causeDadoes). Then, we use eq. (95.19) to write

D∗a ̇D∗a ̇Da=−(Da∗ ̇Da+ 2iσaμa ̇∂μ)D∗a ̇. (95.66)
Thus,D∗a ̇D∗a ̇Da also annihilates Ξ (becauseD∗a ̇ does). Therefore,Wais
invariant under eq. (95.50).
SinceWais a left-handed chiral superfield, it has an expansion in the
form of eq. (95.25). To find the component fields ofWa, we setx=y+
iθσμθ∗in eq. (95.55), and expand inθandθ∗. The result is

V = (θσμθ∗)vμ+θθθ∗λ†+θ∗θ∗θλ+^12 θθθ∗θ∗(D−i∂μvμ), (95.67)
95: Supersymmetry 598

where all component fields have spacetime argumenty. From eq. (95.24),
we see thatDa∗ ̇ =−∂∗a ̇ when it acts on a function ofy,θ, andθ∗. We also
have

Da= (Daθc)∂c+ (Daθ∗c ̇)∂∗c ̇+ (Dayμ)∂μ=∂a+ 0− 2 iσμaa ̇θ∗a ̇∂μ, (95.68)
where∂μis with respect toy. Using eq. (95.68), we find

DaV =θ∗θ∗
[
λa+θa(D−i∂·v)−i(σμσ ̄νθ)a∂μvν+iθθ(σμ∂μλ†)a
]
+.... (95.69)
When we act onDaV withD∗a ̇D∗a ̇=∂a∗ ̇∂∗a ̇ to getWa, only the coefficient
ofθ∗θ∗survives. Since∂∗a ̇∂∗a ̇(θ∗θ∗) = 4, we find

Wa=λa+θa(D−i∂·v)−i(σμσ ̄νθ)a∂μvν+iθθ(σμ∂μλ†)a. (95.70)
We can simplify eq. (95.70) by using the identity

(σμσ ̄ν)ab=−gμνδac− 2 i(SLμν)ab. (95.71)
Remembering thatSLμνis antisymmetric onμ↔ν, and defining the field
strength
Fμν≡∂μvν−∂νvμ, (95.72)

we get

Wa=λa+θaD−(SLμν)acθcFμν+iθθσaμa ̇∂μλ†a ̇. (95.73)
We see thatWainvolves the vector fieldvμonly through its gauge-invariant
field strengthFμν. SinceWais supergauge invariant, this is to be expected.
Next, consider theF term ofWaWa. This term is Lorentz invariant,
and its spacetime integral (like the spacetime integral of anyF term) is
invariant under supersymmetry, and hence could be a term in the action of
a supersymmetric theory. Working out the components, we find

WaWa
∣∣
∣
F
= 2iλaσμaa ̇∂μλ†a ̇−^12 Tr(SLμνSLρσ)FμνFρσ+D^2 , (95.74)
where Tr(SLμνSLρσ) = (SμνL)ac(SρσL)ca. To get the spin matrices into this
form, we used the fact that (SμνL)acis symmetric ona↔c. Now we use
the identity

Tr(SμνLSρσL) =^12 (gμρgνσ−gμσgνρ)−^12 iεμνρσ (95.75)
to get

WaWa
∣∣
∣F= 2iλaσμaa ̇∂μλ†a ̇−^12 FμνFμν−^12 iF ̃μνFμν+D^2 , (95.76)
95: Supersymmetry 599

whereF ̃μν =^12 εμνρσFρσ. We can now identify the kinetic term for the
vector superfield as

Lkin=^14 WaWa
∣∣
∣F+ h.c.
=iλ†σ ̄μ∂μλ−^14 FμνFμν+^12 D^2. (95.77)
We integrated by parts and dropped total divergences to get the second
line. We see that we have the standard kinetic terms for the gauge fieldvμ
and thegauginofieldλ, whileDis an auxiliary field.
All of this generalizes in a straightforward way to the nonabelian case.
We define a matrix-valued vector superfieldV =VaTRa, and a matrix-
valued chiral superfield Ξ = ΞaTRa, whereais an adjoint group index. A
chiral superfield Φ in the representation R still transformsaccording to
eqs. (95.57) and (95.58), but for the vector field we have

e−^2 gV →e−^2 igΞ
†
e−^2 gVe+2igΞ; (95.78)
this reduces to eq. (95.59) in the abelian case.
The field-strength superfield is now

Wa=− 81 gDa∗ ̇D∗a ̇e+2gVDae−^2 gV. (95.79)
Under a supergauge transformation,

Wa→e−^2 igΞWae+2igΞ. (95.80)
Eq. (95.73) still holds, but the derivative that acts onλ†is now the gauge co-
variant derivative for the adjoint representation, andFμνnow includes the
usual nonabelian commutator term. These changes also applyto eq. (95.77),
where we must also trace over the group indices and (for proper normal-
ization) divide by the indexT(R).

Reference Notes
Introductions to supersymmetry can be found inMartin,Siegel,Weinberg
III, andWess & Bagger.

Problems
95.1) Use eq. (95.6) to show that the hamiltonian is positivesemidefinite,
and that a state with zero energy must be annihilated by all the
supercharges.

95: Supersymmetry 600

95.2) Supersymmetry is spontaneously broken if the ground state| 0 〉is not
annihilated by all the supercharges.
a) Use the first of eqs. (95.34) to show that supersymmetry is spon-
taneously broken if〈 0 |F| 0 〉6= 0.
b) Compute{λa,Qb}. Use the result to show that supersymmetry is
spontaneously broken if〈 0 |D| 0 〉6= 0.

95.3) Consider a supersymmetric theory with three chiral superfieldsA,B,
andC, and a superpotentialW=mBC+κA(C^2 −v^2 ), wheremand
vare parameters with dimensions of mass, andκis a dimensionless
coupling constant. This is theO’Raifeartaigh model.
a) Show that one or moreF components is nonzero at the minimum
of the potential, and hence that supersymmetry is spontaneously bro-
ken.
b) Show that the potential is minimized along a line in field space,
and find the masses of the particles at an arbitrary point on this
line. You should find that there is a masslessGoldstone fermion or
goldstinothat is related by supersymmetry to the linear combination
ofFfields that gets a nonzero vacuum expectation value.

95.4)Supersymmetric Quantum Electrodynamics. Consider a supersym-
metric U(1) gauge theory with chiral superfields Φ andΦ with charges
+1 and−1, respectively. Here the bar over the Φ in the fieldΦ ispart
of the name of the field, and does not denoteany sortof conjugation.
We include a gauge invariant superpotentialW=mΦΦ.
a) Work out the lagrangian in terms of the component fields.
b) Eliminate the auxilliary fieldsF,F, andD.

95.5) In a supersymmetric gauge theory with a U(1) factor, wecan add a
Fayet-Illiopoulos termLFI=eξDto the lagrangian, whereDis the
auxilliary field for the U(1) gauge field, andξis a parameter with
dimensions of mass-squared.
a) Explain why adding this term preserves supersymmetry. Explain
why the corresponding gauge field cannot be nonabelian.
b) Add this term to the SQED lagrangian that you found in problem
94.4, and eliminate the auxilliary fields.
c) Minimize the resulting potential. Show that supersymmetry is
spontaneously broken ifξis in a certain range.

95.6)R symmetry.Given a supersymmetric gauge theory (abelian or non-
abelian), consider a global U(1) transformation that changes the

95: Supersymmetry 601

phase of the gaugino fields,λa→e−iαλa; we say that the gauginos
haveR charge+1.
a) IfRsymmetry is to be a good symmetry of the lagrangian, what
relation must hold between theRcharges of the scalar and fermion
components of a chiral superfield that couples to the gauge fields?
b) In additon, what conditions must be placed on the superpotential?
c) Identify theRsymmetry, if any, of supersymmetric quantum elec-
trodynamics.
96: The Minimal Supersymmetric Standard Model 602

96 The Minimal Supersymmetric Standard Model (89, 95)
Model
Prerequisite: 89, 95
Having seen how to construct a general supersymmetric gaugetheory in
section 95, we can now write down a supersymmetric version ofthe Stan-
dard Model.
To do so, we introduce vector superfields for the gauge group SU(3)×
SU(2)×U(1), which include the usual gauge bosons along with their fer-
mionic partners, thegauginos; chiral superfieldsLiI,E ̄I,QαiI,U ̄Iα, andD ̄αI
that include three generations of quarks and leptons along with their scalar
partners, thesquarksandsleptons; and chiral superfieldsHiandH ̄iin the
representations (1, 2 ,−^12 ) and (1, 2 ,+^12 ), which include two copies of the
usual Higgs field along with their fermionic partners, thehiggsinos. We
give all these fields supersymmetric, gauge invariant kinetic terms, and a
superpotential

W=−yIJεijHiLjIE ̄J−y′IJHiQαjID ̄Jα−y′′IJH ̄iQαiIU ̄Jα−μεijH ̄iHj,(96.1)
whereμis a mass parameter. This superpotential generates the usual
Yukawa couplings, among others, and gives a positive mass-squared to both
Higgs fields. We forbid terms of the formH ̄iLiI (which are allowed by
the gauge symmetry) by invoking a discrete symmetry,R parity. UnderR
parity, all Standard Model fields (including both Higgs scalars) are taken to
be even, and all superpartner fields (gauginos, higgsinos, squarks, sleptons)
are taken to be odd.
Supersymmetry is clearly not an exact symmetry of the real world,
and so if present must be spontaneously broken. Correct phenomenology
requires supersymmetry breaking to be triggered by fields other than those
listed above. There are many possibilities for the dynamicsof the fields
in thishidden sector, and an exploration of them is beyond our scope.
However, we can parameterize the effects of the hidden sectorvia aspurion
field. This is a constant chiral superfield of the form

S=m^2 Sθθ , (96.2)
wheremSis thesupersymmetry breaking scale. We coupleSto the quark,
lepton, and Higgs superfields viaDterms of the form

Lspur,D=m−M^2 S†S
{
C(H)H†H+C(H ̄)H ̄†H ̄
+
∑
IJ
[
C(IJL)L†ILJ+C(
E ̄)
IJ E ̄
†
IE ̄J+C
(Q)
IJ Q
†
IQJ
+C(
U ̄)
IJ U ̄
†
IU ̄J+C
(D ̄)
IJ D ̄
†
ID ̄J
]}∣∣
∣∣
D
. (96.3)
96: The Minimal Supersymmetric Standard Model 603

Here we have suppressed all but generation indices; eachCIJ(Φ)is a dimen-
sionless hermitian matrix in generation space. The parametermM is the
messenger scale. Eq. (96.3) gives masses of orderm^2 S/mMto the scalars.
We also coupleSto the chiral gauge superfieldsWa(i)viaF terms of
the form

Lspur,gauge=m−M^1 S
∑
i=1, 2 , 3
C(i)W(i)aWa(i)
∣∣
∣∣
F
+ h.c. , (96.4)
where the sum is over the three gauge-group factors;ais a spinor index.
Eq. (96.4) gives masses of orderm^2 S/mMto the gauginos.
Finally, we coupleSto the chiral superfields viaFterms of the form

Lspur,F=m−M^1 S
∑^28
A=1
CAWA
∣∣
∣∣
F
+ h.c. , (96.5)
whereWAis one of the 28 gauge-invariant terms in the superpotential. In
particular, eq. (96.5) includes a mass term of the formHH ̄ + h.c.for the
Higgs scalars.
Eqs. (96.1) and (96.3–96.5) specify theMinimal Supersymmetric Stan-
dard Model, or MSSM for short. Obviously, it has a complicated phe-
nomenology that is beyond our scope to explore in detail. Onepoint worth
noting is thatRparity implies that the lightest superpartner, or LSP, is
absolutely stable.

Reference Notes
Supersymmetric versions of the Standard Model are discussed inMartin,
Ramond II, andWeinberg III.

Problems
96.1) Explain why we need two Higgs doublets.

96.2) a) Write the mass terms for the Higgs scalars as

LHiggs mass=−m^21 H†H−m^22 H ̄†H ̄−m^23 εij(H ̄iHj+ h.c.), (96.6)
and compute the quartic terms inHandH ̄that arise from eliminating
the auxilliary SU(2) and U(1)Dfields.
b) Find the conditions on the mass parameters in eq. (96.6) inorder
for the potential to be bounded below.
c) Find the conditions on the mass parameters in eq. (96.6) inorder
to have spontaneous breaking of the SU(2)×U(1) symmetry.
96: The Minimal Supersymmetric Standard Model 604

d) Show that there are five physical Higgs particles, two charged and
three neutral.
e) Let tanβ≡v/v ̄ be the ratio of the two Higgs VEVs. Show that
tanβ+ cotβ= (m^21 +m^22 )/m^23. (96.7)
97: Grand Unification 605

97 Grand Unification (89)
Prerequisite: 89
The Standard Model is based on the gauge group SU(3)×SU(2)×U(1),
with left-handed Weyl fields in three copies of the representation (1, 2 ,−^12 )⊕
(1, 1 ,+1)⊕(3, 2 ,+^16 )⊕( ̄ 3 , 1 ,−^23 )⊕( ̄ 3 , 1 ,+^13 ), and a complex scalar field
in the representation (1, 2 ,−^12 ). The lagrangian includes all terms of mass
dimension four or less that are allowed by the gauge symmetries and Lorentz
invariance.
To complete the specification of the Standard Model, we need twenty
real numbers: the three gauge couplings; the three diagonalentries of each
of the three diagonalized Yukawa coupling matrices (for theup quarks, the
down quarks, and the charged leptons); the four angles in theCKM mixing
matrix for the quarks; the vacuum angles for the SU(3) and SU(2) gauge
groups; the scalar quartic coupling; and the scalar mass-squared.
The goal ofgrand unificationis to construct a more compact model
with fewer parameters by supposing that the Standard Model is the result
of the spontaneous breaking of a larger gauge symmetry. The simplest
model along these lines is the Georgi–Glashow SU(5)model. Its start-
ing point is thegrand unified gauge group SU(5). We include a scalar
field Φ = ΦaTa in the adjoint or 24 representation, and assume that
the scalar potential for this field results in a vacuum expectation value
(VEV) of the form〈 0 |Φ| 0 〉= diag(−^13 ,−^13 ,−^13 ,+^12 ,+^12 )V. As we saw in
section 84, this VEV spontaneously breaks the gauge symmetry down to
SU(3)×SU(2)×U(1). The generator of the unbroken U(1) subgroup is
T^24 =cdiag(−^13 ,−^13 ,−^13 ,+^12 ,+^12 ), wherec^2 = 3/5. It will prove convenient
to write
T^24 =

√
3
5 Y , (97.1)
and express the U(1) charge as the value ofY rather than the value ofT^24.
We also note that the SU(5) breaking scaleV must be considerably larger
than the SU(2)×U(1) breaking scalev∼250 GeV in order to suppress the
observable effects of the extra gauge fields.
Under the SU(3)×SU(2)×U(1) subgroup, the fundamental and anti-
fundamental representations of SU(5) transform as

5 →(3, 1 ,−^13 )⊕(1, 2 ,+^12 ). (97.2)
5 →( ̄ 3 , 1 ,+^13 )⊕(1, 2 ,−^12 ). (97.3)
Next we use eq. (97.2) to find that the product 5⊗5 transforms as

5 ⊗ 5 →(6, 1 ,−^23 )S⊕(3, 2 ,+^16 )S⊕( ̄ 3 , 1 ,−^23 )S
⊕( ̄ 3 , 1 ,−^23 )A⊕(3, 2 ,+^16 )A⊕(1, 3 ,+1)A, (97.4)
97: Grand Unification 606

where the subscripts indicate the symmetric and antisymmetric parts of
the product. In terms of SU(5), we have

5 ⊗5 = 15S⊕ (^10) A. (97.5)
Comparing eqs. (97.4) and (97.5), we find
10 →( ̄ 3 , 1 ,−^23 )⊕(3, 2 ,+^16 )⊕(1, 3 ,+1). (97.6)
From eqs. (97.2) and (97.6), we see thatone generation of quark and lepton
fields fits exactly into the representation 5 ⊕ 10 of SU(5).
We therefore define a left-handed Weyl fieldψiin the5 representation
of SU(5), and a left-handed Weyl fieldχij=−χjiin the 10 representation.
The gauge covariant derivatives of these fields are
(Dμψ)i=∂μψi−ig 5 Aaμ(T 5 a)ijψj
=∂μψi+ig 5 Aaμ(Ta)jiψj, (97.7)
(Dμχ)ij=∂μχij−ig 5 Aaμ(T 10 a)ijklχkl
=∂μχij−ig 5 Aaμ[(Ta)ikχkj+ (Ta)jlχil], (97.8)
whereg 5 is the SU(5) gauge coupling andTais the generator matrix in the
fundamental representation. The kinetic terms for these fields are
Lkin=iψ†iσ ̄μ(Dμψ)i+^12 iχ†ijσ ̄μ(Dμχ)ij, (97.9)
where the implicit sum overiandj is unrestricted; this necessitates the
prefactor of one-half in the second term to avoid double counting. The
interaction terms with the gauge fields then work out to be
Lint=−g 5
[
ψ†i(ATμ)ij ̄σμψj+χ†ji(Aμ)ikσ ̄μχkj
]
, (97.10)
whereAμ=AaμTais the matrix-valued gauge field, andATμis its transpose.
Note that we have written the factors in matrix-multiplication order (with
a trace for the second term).
We can identify the components ofψiandχijas
ψi= ( d ̄r d ̄b d ̄g e −ν ), (97.11)
χij =







0 ̄ug −u ̄b ur dr
−u ̄g 0 u ̄r ub db
u ̄b −ur 0 ug dg
−ur −ub −ug 0 ̄e
−dr −db −dg −e ̄ 0








, (97.12)
97: Grand Unification 607

wherer,b, andgstand for the three colors (red, blue, and green). We can
also write the gauge fields as

AaTa=







Grr−^13 cB Grb Grg √^12 Xr^1 √^12 Xr^2
Gbr Gbb−^13 cB Gbg √^12 Xb^1 √^12 Xb^2
Ggr Ggb Ggg−^13 cB √^12 Xg^1 √^12 Xg^2
√^1
2 X
†r
1
√^1
2 X
†b
1
√^1
2 X
†g
1
1
2 W
(^3) + 1
2 cB
√^1
2 W

√^1
2 X
†r
2
√^1
2 X
†b
2
√^1
2 X
†g
2
√^1
2 W

− − 1
2 W
(^3) + 1
2 cB







,
(97.13)
where the Lorentz index has been omitted. HereB is the hypercharge
gauge field, andW^3 and

√
2 W±=W^1 ±iW^2 are the SU(2) gauge fields.
The gluon fieldsGijare subject to the constraintGrr+Gbb+Ggg= 0. The
Xαifields correspond to the broken generators of SU(5), and hence become
massive; hereiis an SU(2) index andαis an SU(3) index. As we saw in
section 84, theXαifields transform as (3, 2 ,−^56 ) under SU(3)×SU(2)×U(1),
and their mass isMX= 6 √^52 g 5 V.
If we substitute eqs. (97.11–97.13) into eq. (97.10), we findthe usual
interactions of the SU(3)×SU(2)×U(1) gauge fields with the quarks and
leptons, but with √
5
3 g^1 =g^2 =g^3 =g^5. (97.14)

These relations among the gauge couplings hold in theMS renormalization
scheme; later we will discuss a modified scheme that is more appropriate
at energies well belowMX.
We also find the couplings of theXfield to quarks and leptons; these
work out to be

LX,int=−√^12 g 5
[
X 1 †αμ(d ̄α† ̄σμe−e ̄† ̄σμdα+u†β ̄σμu ̄γεαβγ)
+X 2 †αμ(−d ̄α† ̄σμν+ ̄e† ̄σμuα+d†β ̄σμu ̄γεαβγ)
]
+ h.c.
=−√^12 g 5 Xiμ†α(εijd ̄α†σ ̄μℓj−εije ̄† ̄σμqjα+q†βiσ ̄μ ̄uγεαβγ) + h.c.
≡ −√^12 g 5 Xiμ†αJαiμ+ h.c. , (97.15)
where the last line defines the currentJμthat couples to theXμfield. (To
include more than one generation, we add a generation indexI to each
quark and lepton field, and sum over it.) The most interestingfeature of
eq. (97.15) is that the first two terms in the current have baryon number
B= +^13 and lepton numberL= +1, while the third term hasB=−^23
andL= 0. Thus exchange of anXboson can violate baryon and lepton

97: Grand Unification 608

number conservation, leading to phenomena such as proton decay. Proton
decay has not been observed; the limit on the rate 1/τ forp→e+π^0 is
τ > 1033 yr. A rough estimate of 1/τ from eq. (97.15) is g^45 m^5 p/ 8 πMX^4.
Takingg 5 ∼g 2 ∼ 0 .6, we find that we must haveMX> 3 × 1015 GeV.
We still need a scalar field in the representation (1, 2 ,−^12 ). The smallest
complete representation of SU(5) that includes this piece is the5. Call the
corresponding fieldHi; we can identify its components as

Hi= (φr φb φg φ− −φ^0 ). (97.16)
The possible gauge-invariant Yukawa couplings with theψiandχijfields
are
LYuk=−yHiψjχij −^18 y′′εijklmHi†χjkχlm+ h.c.; (97.17)

with three generations,yandy′′become matrices in generation space. We
can write outLYukusing eqs. (97.11), (97.12), and (97.16); the result is

LYuk= −yεijφiℓj ̄e−yεijφiqαjd ̄α−y′′φ†iqαi ̄uα
−yεαβγφαd ̄β ̄uγ−yεijφαqαiℓj−y′′φ†αu ̄αe ̄+ h.c.. (97.18)
The terms on the first line are those of the Standard Model, except that
the down-quark Yukawa coupling matrix (calledy′ in section 89) is the
same as the charged-lepton Yukawa coupling matrix (calledy in section
88). Since the quark and lepton masses are directly proportional to the
Yukawa couplings, eq. (97.18) predicts

mb=mτ, ms=mμ, md=me. (97.19)
These relations hold in theMS renormalization scheme; later we will discuss
a modified scheme that is more appropriate at energies well belowMX. The
terms on the second line of eq. (97.18) are the couplings of the colored scalar
fieldφto the quarks and leptons; we see that these couplings, like those of
theXμfield, violate baryon and lepton number conservation. Sincefirst-
generation Yukawa couplings are smaller than gauge couplings by a factor
of 10^5 , the limit onMφfrom proton decay is roughlyMφ> 1010 GeV.
To computeMφ, we need the complete scalar potential. For simplic-
ity, we assume a Z 2 symmetry under Φ↔ −Φ. Then the most general
renormalizable potential is

V(Φ,H) = −^12 m^2 ΦTr Φ^2 +^14 λ 1 Tr Φ^4 +^14 λ 2 (Tr Φ^2 )^2
+m^2 HH†H+^14 κ 1 (H†H)^2 −^12 κ 2 H†Φ^2 H. (97.20)
We take all the parameters (m^2 Φ,m^2 H,λ 1 ,λ 2 ,κ 1 ,κ 2 ) to be positive. We
found in problem 84.1 that in this case the first line of eq. (97.20) is mini-
mized by Φ = diag(−^13 ,−^13 ,−^13 ,+^12 ,+^12 )V, withV^2 = 36m^2 Φ/(7λ 1 + 30λ 2 ).

97: Grand Unification 609

From the first and third terms on the second line of eq. (97.20), we find that
the masses-squared of theφ∼(1, 2 ,−^12 ) andφ∼( ̄ 3 , 1 ,+^13 ) scalar fields are

m^2 φ=m^2 H−^18 κ 2 V^2 , (97.21)
Mφ^2 =m^2 H− 181 κ 2 V^2. (97.22)
We want m^2 φ ∼ −(100 GeV)^2 andMφ^2 >+(10^10 GeV)^2. This requires
m^2 H to be equal to^18 κ 2 V^2 to at least sixteen significant digits (but not
exactly). There is no obvious reason for the parameters in eq. (97.20) to
satisfy this odd relation; we would more naturally expectm^2 φandMφ^2 to
have the same order of magnitude (and furthermore to haveκ 2 ∼g 52 and
henceMφ∼MX > 1015 GeV). This is thefine tuning problemof grand
unified theories. More generally, we can ask why the breakingscale of
the grand unified group is so much larger than the breaking scale of the
electroweak subgroup; this isgauge hierarchy problem.
Since theXμ andφ fields are so heavy, we can integrate them out,
generating effective interactions among the quarks and leptons.^1 For the
Xμfield, we get the leading term (in a double expansion in powersofg 5 and
inverse powers ofMX) by ignoring the kinetic energy and other interactions
of theXμfield, solving the equations of motion forXμthat follow from
LX,mass+LX,int, whereLX,intis given by eq. (97.15) and

LX,mass=−MX^2 X†iμαXαiμ, (97.23)
and finally substituting the solutions back intoLX,mass+LX,int. This is
equivalent to evaluating tree-level Feynman diagrams witha singleXex-
changed. The result is

LX,eff=
1
2 MX^2
Jiμ†αJαiμ. (97.24)
Keeping only fields from the first generation, we find that the baryon- and
lepton-number violating terms inLX,effare

L|X,∆Beff|=1=
g^25
2 MX^2
εijεαβγ(d ̄α†σ ̄μℓi− ̄e† ̄σμqiα) ̄u†βσ ̄μqjγ+ h.c.
=−
g 52
MX^2
εijεαβγ
[
(ℓiqjγ)(d ̄α†u ̄†β) + ( ̄e†u ̄†γ)(qiαqjβ)
]
+ h.c. , (97.25)
where the second line follows from a Fierz identity and a relabeling of
the color indices in the second term. We can treat theφfield similarly;

(^1) We should also integrate out the heavy components of Φ, whichtransform as (8, 1 ,0)⊕
(1, 3 ,0)⊕(1, 1 ,0) under SU(3)×SU(2)×U(1), but these do not couple directly to quarks
and leptons.

97: Grand Unification 610

see problem 97.2. We will compute the decay rate forp→ e+π^0 from
eq. (97.25) in problem 97.4.
Once the heavy fields have been integrated out, we can apply theMS
renormalization scheme to the theory with the remaining light fields. This
is not the same asMS for the original theory, because now only light fields
circulate in loops. (Loops of heavy fields contribute to corrections to the
effective interactions.) With the usual fields of the Standard Model, we
find from our results in sections 66 and 73 that the one-loop beta functions
for the three gauge couplings are given by

μ
d
dμ
gi=
bi
16 π^2
gi^3 +O(g^5 i), (97.26)
with

b 3 =−11 +^43 n , (97.27)
b 2 =−^223 +^43 n+^16 , (97.28)
b 1 = +^209 n+^16 , (97.29)
wheren= 3 in the number of generations; the +^16 contributions tob 2
andb 1 are from the φfield. These formulae apply forμ < MX. (We
are assuming that the heavy scalars do not have masses much less than
MX.) Forμ≥MX, we must restore the heavy fields, and then eq. (97.14)
applies. If we now neglect the higher-loop corrections, integrate eq. (97.26)
for each coupling, impose eq. (97.14) atμ=MX, and setg 2 =e/sinθWand
g 1 =e/cosθW, we find forμ < MXthat

1
α 3 (μ)
=
1
α 5 (MX)
+
b 3
2 π
ln(MX/μ), (97.30)
sin^2 θW(μ)
α(μ)
=
1
α 5 (MX)
+
b 2
2 π
ln(MX/μ), (97.31)
cos^2 θW(μ)
α(μ)
=
5 / 3
α 5 (MX)
+
b 1
2 π
ln(MX/μ). (97.32)
The quantities on the left-hand sides are measured atμ=MZto be

α 3 (MZ) = 0. 1187 ± 0. 0020. (97.33)
1 /α(MZ) = 127. 91 ± 0. 02 , (97.34)
sin^2 θW(MZ) = 0. 23120 ± 0. 00015. (97.35)
97: Grand Unification 611

We can use eqs. (97.30–97.32) to solve for 1/α 5 (MX) and ln(MX/MZ) in
terms of the known parametersα(MZ) andα 3 (MZ); the result is

1
α 5 (MX)
=
1
b 1 +b 2 −^83 b 3
(
−b 3
α(MZ)
+
b 1 +b 2
α 3 (MZ)
)
, (97.36)
ln(MX/MZ) =
2 π
b 1 +b 2 −^83 b 3
(
1
α(MZ)
−
8 / 3
α 3 (MZ)
)
. (97.37)

Plugging in eqs. (97.27–97.29) and eqs. (97.33–97.34), we find 1/α 5 (MX) =
41 .5 andMX= 7× 1014 GeV; two-loop corrections lowerMXto 4× 1014 GeV.
This value ofMXis about an order of magnitude below the lower limit
imposed by proton decay.
We can also use eqs. (97.30–97.32) to express sin^2 θW(MZ) in terms of
α(MZ) andα 3 (MZ); the result is

sin^2 θW(MZ) =
1
b 1 +b 2 −^83 b 3
(
b 2 −b 3 + (b 1 −^53 b 2 )
α(MZ)
α 3 (MZ)
)
. (97.38)

This is a prediction of the SU(5) model that we can test. Plugging in
eqs. (97.27–97.29) and eqs. (97.33–97.34), we find sin^2 θW(MZ) = 0.207.
Two-loop corrections raise this to 0. 210 ± 0 .001. Comparing with eq. (97.35),
we see that the SU(5) prediction is too low by about 10%.
The situation improves considerably if we consider the Minimal Su-
persymmetric Standard Model, discussed in section 96. In this case the
beta-function coefficients become

b 3 =−9 + 2n , (97.39)
b 2 =−6 + 2n+ 1, (97.40)
b 1 = +^103 n+ 1. (97.41)
Now we find sin^2 θW(MZ) = 0.231, with two-loop corrections raising it to
0 .234; there are, however, numerous sources of uncertainty related to the
masses of the supersymmetric particles. We also findMX= 2× 1016 GeV;
this result (which is not changed significantly by two-loop corrections) is
high enough to avoid too-rapid proton decay.
Next, let us consider the predicted equality of the down quark and
charged lepton masses, eq. (97.19). These relations are subject to renormal-
ization; see problem 97.5. However, the one-loop corrections from gauge-
boson exchange cancel in the predicted ratios

me
mμ
=
md
ms
,
mμ
mτ
=
ms
mb
. (97.42)
97: Grand Unification 612

Alas, these predictions are not satisfied, in the first case byan order of
magnitude. Resolving this problem requires either a more complicated
set of Higgs fields, and/or including higher-dimension, nonrenormalizable
terms in the lagrangian that are suppressed by inverse powers of the some
mass scale larger thanMX, such as the Planck massMP= 1. 2 × 1019 GeV.
To get neutrino masses in the SU(5) model (see section 91), wemust add
left-handed Weyl fields ̄νI that are singlets of SU(5), and couple them to
the neutrinos viaLYuk=− ̃yIJHi†ψiIν ̄J.
A more elegant scheme starts with SO(10) as the grand unified gauge
group. SO(10) has a complex sixteen dimensionalspinor representation
that transforms as 1⊕ ̄ 5 ⊕10 under the SU(5) subgroup; thus, each gen-
eration of fermions (including ̄ν) fits into a single Weyl field in this 16
representation. A scalar field in the 10 representation is needed for the
Standard Model Higgs field, and additional scalars in higherdimensional
representations (such as the 45 dimesional adjoint representation and the

are needed to break SO(10) down to SU(3)×SU(2)×U(1).
A great variety of grand unified models can be constructed, with and
without supersymmetry. Which, if any, are relevant to the natural world is
a question yet to be answered.
Problems
97.1) Is the gauge symmetry of the SU(5) model anomalous? If it is, modify
the model to turn it into a consistent quantum field theory. Prereq-
uisite: section 75. Hint: see problem 70.4.

97.2) Compute the ∆B=±1 terms in the effective lagrangian that arise
fromφexchange.

97.3) Let us write eq. (97.25) as

Leff=−ZC 1 C 1 O 1 −ZC 2 C 2 O 2 + h.c. , (97.43)
whereO 1 ≡εijεαβγ(ℓiqjγ)(d ̄α†u ̄†β) andO 2 ≡εijεαβγ( ̄e†u ̄†γ)(qiαqjβ),
ZC 1 andZC 2 are renormalizing factors, andC 1 andC 2 are coefficients
that depend on theMS renormalization scaleμ. Atμ=MX, we have
C 1 (MX) =C 2 (MX) = 4πα 5 (MX)/MX^2.
a) Working in Lorenz gauge, and using the results of problems88.7
and 89.5, show that the one-loop contribution toZC 1 from gauge-
boson exchange is given byZmin spinor electrodynamics in Lorenz
gauge, with
(−1)(+1)e^2 →
[
0 +εα
′β′γ
(T 3 a)α′α(T 3 a)β′β/εαβγ
]
g 32
97: Grand Unification 613

+
[
εi
′j′
(T 2 a)i′i(T 2 a)j′j/εij+ 0
]
g^22
+
[
(−^12 )(+^16 ) + (+^13 )(−^23 )
]
g 12. (97.44)
Evaluate these coefficients.
b) Similarly, compute the one-loop contribution toZC 2 from gauge-
boson exchange.
c) Compute the corresponding anomalous dimensionsγ 1 andγ 2 ofC 1
andC 2.
d) Compute the numerical values ofC 1 (μ) andC 2 (μ) atμ= 2 GeV.
For simplicity, take the top quark mass equal toMZ, and all other
quark masses less than 2 GeV. Ignore electromagnetic renormalization
belowMZ.
97.4) Consider the proton decay mode with the most stringentexperimental
bound,p→e+π^0. The terms in eq. (97.43) relevant for this mode are

Leff=C 1 εαβγ(euγ)(d ̄α†u ̄†β) + 2C 2 εαβγ( ̄e†u ̄†γ)(dαuβ) + h.c.. (97.45)
Note that, under the SU(2)L×SU(2)Rglobal symmetry of QCD that
we discussed in section 83, the operatoru(d ̄†u ̄†) transforms as the
first component of a (2,1) representation, while the operator ̄u†(du)
is related by parity, and transforms as the first component ofa (1,2)
representation. At low energies, we can replace these operators (up to
an overall constant factor) with hadron fields with the same properties
under Lorentz and SU(2)L×SU(2)R×U(1)Vtransformations.
a) Show thatPL(uN) 1 andPR(u†N) 1 transform appropriately. Here
u= exp[iπaTa/fπ], whereπais the triplet of pion fields, andNiis
the Dirac field for the proton-neutron doublet.
b) Show that the low-energy version of eq. (97.45) is then
Leff=C 1 AECPL(uN) 1 + 2C 2 AECPR(u†N) 1 + h.c. , (97.46)
whereECis the charge conjugate of the Dirac field for the electron
(in other words,ECis the Dirac field for the positron), andAis a
constant with dimensions of mass-cubed. Lattice calculations have
yielded a value ofA= 0.0090 GeV^3 forμ= 2 GeV.
c) Write out the terms in eq. (97.46) that contain the proton field and
either zero or oneπ^0 fields.
d) Compute the amplitude forp→e+π^0. Note that there are two
contributing Feynman diagrams: one where eq. (97.46) supplies the
97: Grand Unification 614

proton-positron-pion vertex, and one where the proton emits a pion
via the interaction in eq. (83.30), and then converts to a positron via
the no-pion terms in eq. (97.46). Neglect the positron mass. Hint:
your result should be proportional to 1 +gA.
e) Compute the spin-averaged decay rate forp→e+π^0. Use the
values ofC 1 andC 2 forμ= 2 GeV that you computed in problem
97.3. How does your answer compare with the naive estimate we
made earlier? Hint: your result should be proportional toC 12 + 4C 22.
97.5) Consider the Yukawa couplings for the the down quark and charged
lepton of one generation,

LYuk=−Zyyεijφiℓj ̄e−Zy′y′εijφiqαjd ̄α, (97.47)
where we have included renormalizing factors.
a) Consider one-loop contributions from gauge-boson exchange to
Zy′/Zy. Show that the only contributions of this type that do not
cancel in the ratio are those where the gauge boson connects the two
fermion lines.
b) Show that, in Lorenz gauge, these contributions toZy′ andZy
are given byZmin spinor electrodynamics in Lorenz gauge, with a
replacement analogous to eq. (97.44) that you should specify.
c) Letr≡y′/y, and compute the anomalous dimension ofr.
d) Taker(MX) = 1, and evaluater(MZ). For simplicity, take the top
quark mass equal toMZ.
e) BelowMZ, treat the top quark as heavy, and neglect the small elec-
tromagnetic contribution to the anomalous dimension ofr. Compute
r(mb), wheremb=mb(mb) = 4.3 GeV is the bottom quark mass pa-
rameter. Use your results to predict the tau lepton mass. Howdoes
your prediction compare with its observed value,mτ= 1.8 GeV?
Bibliography
M. V. Berry and K. E. Mount,Semiclassical approximations in wave
mechanics, Rep. Prog. Phys 35 , 315 (1972), available online at
http://www.phy.bris.ac.uk/people/berrymv/publications.html.
Lowell S. Brown,Quantum Field Theory(Cambridge 1994).
Sidney Coleman,Aspects of Symmetry (Cambridge 1985).
Ta-Pie Cheng and Ling-Fong Li,Gauge Theory of Elementary Parti-
cles(Oxford 1988).
John Collins,Renormalization(Cambridge 1984).
Howard Georgi,Weak Interactions and Modern Particle Theory(Ben-
jamin/Cummings 1984).
Claude Itzykson and Jean-Bernard Zuber, Quantum Field Theory
(McGraw–Hill 1980).
Stephen P. Martin,A Supersymmetry Primer, available online at
http://arxiv.org/abs/hep-ph/9709356.
MILC Collaboration, Phys. Rev. D 70, 114501 (2004), available online
at http://arxiv.org/abs/hep-lat/0407028.
T. Muta,Foundations of Quantum Chromodynamics (World Scien-
tific 1998).
Abraham Pais,Inward Bound(Oxford 1986).
Michael E. Peskin and Daniel V. Schroeder,An Introduction to Quan-
tum Field Theory(Westview 1995).
Chris Quigg,Gauge Theories of the Strong, Weak and Electromag-
netic Interactions(Westview 1983).
Pierre Ramond (I),Field Theory: A Modern Primer(Addison-Wesely
1990).
Pierre Ramond (II),Journeys Beyond the Standard Model(Perseus
1999).
Warren Siegel,Fields, available online at
http://arxiv.org/abs/hep-th/9912205.
615
Jan Smit,Introduction to Quantum Fields on a Lattice(Cambridge
2002).
George Sterman,An Introduction to Quantum Field Theory(Cam-
bridge 1993).
Steven Weinberg,The Quantum Theory of Fields, Volumes I, II, and
III (Cambridge 1995).
Julius Wess and Jonathan Bagger,Supersymmetry and Supergravity
(Princeton 1992).
Anthony Zee,Quantum Field Theory in a Nutshell(Princeton 2003).
Errata for this book are maintained at
http://www.physics.ucsb.edu/∼mark/qft.html.

Current experimental results on elementary particles are available from the
Particle Data Group at http://pdg.lbl.gov.

Essentially all papers on elementary particle theory written after 1992 can
be found in the hep-th (high energy physics, theory), hep-ph(high en-
ergy physics, phenomonology), and hep-lat (high energy physics, lattice)
archives at http://arXiv.org.

616
This is a offline tool, your data stays locally and is not send to any server!
Feedback & Bug Reports