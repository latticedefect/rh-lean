# Ch7 Publication Prep — Handoff Note
## 2026-06-06

### What's Done (11 scripts, all passing)
Scripts 01–11 in `sage/` cover §7.1–§7.7. All run clean. All pointers updated (zero fresh_derivation/paper_gold references remain in chapter.md).

### What Needs Doing Next

**Priority 1: Full Spectrum Engine (script 12)**

The old thesis ch2 §2.9 says "15 particles with full 8-digit precision" through the genuine engine. Script `fresh_derivation/50_hy_bridge/213_per_particle_RHS_fano_channels.sage` maps the 8 RHS slots to Fano-octonion channels but only shows alpha/pion explicitly.

**The RHS arrays for quarks are in ch2:**
- Up (line 1044): a=82, g(-1)=-102=-β₁, Re g(i)=23=H(263), mod-3₁=9=n_c², mod-3₂=37=Z_B²+1, digits=[94,-101,13,-12,99,105,-73,39]
- Down (line 1054): a=133=dim E₇, g(1)=266, Im g(i)=112, g'(1)=894=6×149, digits=[33,75,7,106,14,62,-72,41]  
- Strange (line 1068): a=-37, g(-1)=28=σ₁×b, g'(-1)=105=n_c×S×b, Re g(i)=-77, Im g(i)=95, mod-3₁=48=|Φ(F₄)|, digits=[57,60,-8,56,-35,-33,-65,-106]

**Task**: Build `12_full_spectrum_engine.sage` that runs ALL 15+ particles through the genuine engine with:
- Full 8-value RHS as framework-constant formulas
- Fano-channel decomposition (scalar/J/3 color pairs)
- Mass derivation and PDG comparison
- The Fano-octonion channel structure from script 213

**Priority 2: Mixing angles from the Lagrangian**
Check whether sin²θ₁₂ = 4/13, sin²θ_W = 34/147, etc. emerge from the same constraint system or are separate identifications. The old ch2 §3.4 has the derivation.

**Priority 3: §7.7 prose rewrite**
With the full engine running, rewrite §7.7 to explain:
- Quarks are 1D confined (in-plane 32, not 144) 
- Golden values are OUTPUTS (digits carry orbit-a resonance)
- Each quark carries a force in its frustration
- Heavy quarks climb the Freudenthal ladder
- The Fano-channel structure of the RHS

### Key Sources (in priority order)
1. `thesis/chapters/ch2_spectrum.md` — the complete per-particle constraint tables
2. `fresh_derivation/50_hy_bridge/213_per_particle_RHS_fano_channels.sage` — Fano channel mapping
3. `thesis_final/08_gauge_group_fcc/chapter.md` §8.1.9 — WHY quarks see golden (in-plane 2D tiling)
4. `thesis_final/10_sm_lagrangian/chapter.md` §10.6.5 — assembled Lagrangian coefficient table
5. `thesis_final/13_engagements_open_conclusions/chapter.md` §13.7.5 — physical picture of quarks

### Context That Took Work to Build
- The Kerr cell at d=8 has golden extremality 1/√5; quarks at lower effective d see different extremality
- The confinement cost 112 = 2×56 = doubled E₇-fund BPS charges
- The 8 RHS slots = 8 octonion-Fano channels (scalar e₀ + J=e₇ + 3 color pairs)
- The matrix A is the DFT on Z/12 = Z/4 × Z/3 (J-phases × Fano color lines)
- Golden values emerge because the 2D tiling eigenvalue IS the orbit-a pair {1/φ, -φ}
- The top quark's 2/3 = cos²(magic angle) IS the Kerr extremality at d_eff=6
- Conjecture C3 (the universal closed-form R_k) is formalization, not a derivation gap
