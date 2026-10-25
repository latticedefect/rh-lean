# The email (2026-08-30, v14 - errata plus one short paragraph, Tom's shape). Tom edits before sending.

Subject: two sign typos in 2608.12210, and one finite example for your §5

To: Neil Turok, Maegan Anderson, Franz Herzog
Cc: Sam Bateman

Hi Neil, Maegan, Franz, and Sam,

I was reading "On divergences in a four-derivative scalar field theory" and rebuilt the RG consistency of §6 in sympy to be sure I was following it, and I think two signs in the printed tables are wrong. In (6.14) the two-loop λ₄³ term of β₄ is printed as −(80/9)λ₄³, but the +40/(9ε) pole in (6.11) gives +(80/9). With the minus sign the trajectory λ₄ = −½λ₃² isn't preserved at two loops, since β₄ + λ₃β₃ leaves 20λ⁶/9 behind. In (6.12) the 1/ε² coefficient of λ₄³ is printed as −5600/27 where I get +5600/27. That's the one change that makes δ₂ reduce to your (6.19) on the perfect-square line, and it's also what the pole recursion gives once β₄ is fixed. Everything else came out at zero residual: δ_σ, δ₁, β₃, γ_σ, the 1/ε³ terms, and the six-loop lift through g = −3λ². With both signs flipped, (6.20) holds at three loops exactly. The script is attached. Apologies if a later version has already caught these.

Also, in §5 you say you'd like other examples of a gravitational identity protecting a structural property of a flat-space theory. I have one that lives on a single 15x15 integer matrix, the isogeny graph of the supersingular elliptic curves in characteristic 167, which Sage builds in one line. Its row sum is a Ward identity that makes the constant vector an exact massless mode, Deligne's theorem puts everything else above a fixed gap, and if you run a discrete Ricci flow on it as the gravitational parent the gap doesn't close, it grows. The same matrix has an indefinite energy form of signature (8, 7) with an exact parity operator, and the four-derivative operator on it commutes with that parity, which looked to me like a finite version of your ghost-parity construction. If any of that sounds interesting I can send over a short notebook that computes all of it. If not, no need to reply; I know who I am and how this sounds.

Tom

Attachments: attachment_1_audit_2608.12210.py (+ output); one_object.ipynb only if they ask.
