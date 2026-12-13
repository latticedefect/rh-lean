import Vendor.Whole.Dec12.OpenaiErh.AlpoLevel
import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import Vendor.Whole.Dec12.OpenaiErh.ConstructionA
import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec12.OpenaiErh.ExcessJoin
import Vendor.Whole.Dec12.OpenaiErh.FrobTorus
import Vendor.Whole.Dec12.OpenaiErh.GmJoin
import Vendor.Whole.Dec12.OpenaiErh.GoldenDoor
import Vendor.Whole.Dec12.OpenaiErh.Isometry32
import Vendor.Whole.Dec12.OpenaiErh.LevelJoin
import Vendor.Whole.Dec12.OpenaiErh.ManySiteLevelZ
import Vendor.Whole.Dec12.OpenaiErh.ManySitePrice
import Vendor.Whole.Dec12.OpenaiErh.OneSitePrice
import Vendor.Whole.Dec12.OpenaiErh.RootCheck
import Vendor.Whole.Dec12.OpenaiErh.Rung32
import Vendor.Whole.Dec12.OpenaiErh.Split32

-- Every theorem of this folder's modules that are in the tree, checked from the tree (CLAUDE.md "The loop").
#print axioms RH.AlpoSkeleton.PChar.mk_eq_of_changeLevel_eq
#print axioms RH.AlpoSkeleton.PChar.mk_eq_one
#print axioms RH.AlpoSkeleton.PChar.of_self
#print axioms RH.AlpoSkeleton.PChar.of_one
#print axioms RH.AlpoSkeleton.PChar.of_inv
#print axioms RH.AlpoSkeleton.PChar.chi_ne_one
#print axioms RH.AlpoSkeleton.HasWindows.mono
#print axioms RH.AlpoSkeleton.Level.mem_cyc
#print axioms RH.AlpoSkeleton.Level.wt_cyc
#print axioms RH.OpenAIERH.Tensor.code_eq_tpow
#print axioms RH.OpenAIERH.Tensor.code_pure
#print axioms RH.OpenAIERH.Tensor.sum_hole_mul
#print axioms RH.OpenAIERH.Tensor.sum_code_mul
#print axioms RH.OpenAIERH.Tensor.walsh_walsh
#print axioms RH.OpenAIERH.Tensor.price_walsh_le
#print axioms RH.OpenAIERH.Tensor.price_le_walsh
#print axioms RH.OpenAIERH.Tensor.price_walsh_eq_of_v_two
#print axioms RH.OpenAIERH.Tensor.price_walsh_two_adic
#print axioms RH.OpenAIERH.Tensor.rowCode_orth
#print axioms RH.OpenAIERH.Tensor.constrA_even_dot
#print axioms RH.OpenAIERH.Tensor.constrA_iso
#print axioms RH.OpenAIERH.Tensor.gram_even
#print axioms RH.OpenAIERH.Tensor.det_isUnit
#print axioms RH.OpenAIERH.Tensor.gram_rootB
#print axioms RH.OpenAIERH.Tensor.e8Inv_mul
#print axioms RH.OpenAIERH.Tensor.rootB_recon
#print axioms RH.OpenAIERH.Tensor.rootB_mem
#print axioms RH.OpenAIERH.Tensor.phi_mem
#print axioms RH.OpenAIERH.Tensor.self_orth
#print axioms RH.OpenAIERH.Tensor.even_dot
#print axioms RH.OpenAIERH.Tensor.gram_phi
#print axioms RH.OpenAIERH.Tensor.phi_injective
#print axioms RH.OpenAIERH.Tensor.phi_surjective
#print axioms RH.OpenAIERH.Tensor.constructionA_e8
#print axioms RH.OpenAIERH.Tensor.code_row_word
#print axioms RH.OpenAIERH.Join.card_quot_under
#print axioms RH.OpenAIERH.Join.isArithFrobAt_iff
#print axioms RH.OpenAIERH.Join.galEquivZMod_eq_of_frob
#print axioms RH.OpenAIERH.Join.isFrob_iff
#print axioms RH.OpenAIERH.Join.mem_pPlaces_iff_liesOver
#print axioms RH.OpenAIERH.Join.sum_deg_pPlaces
#print axioms RH.OpenAIERH.Join.sum_weight_pPlaces
#print axioms RH.OpenAIERH.Join.mass_galPow
#print axioms RH.OpenAIERH.Join.mass_eq_charSum
#print axioms RH.OpenAIERH.Join.frobCount_eq_charSums
#print axioms RH.OpenAIERH.Join.primeWeight_eq_charSums
#print axioms RH.OpenAIERH.Join.sumLamChi_eq_prime_add
#print axioms RH.OpenAIERH.Join.frobRiesz_eq_sumLamChi
#print axioms RH.OpenAIERH.Tensor.rung_disc
#print axioms RH.OpenAIERH.Tensor.rung_horizons
#print axioms RH.OpenAIERH.Tensor.rung_frobenius
#print axioms RH.OpenAIERH.Tensor.rung_inversion
#print axioms RH.OpenAIERH.Tensor.ergo_pole
#print axioms RH.OpenAIERH.Tensor.ergo_equator
#print axioms RH.OpenAIERH.Tensor.flip_double
#print axioms RH.OpenAIERH.Tensor.frob_double
#print axioms RH.OpenAIERH.Tensor.card_cube
#print axioms RH.OpenAIERH.Tensor.walsh_walsh_frob
#print axioms RH.OpenAIERH.Tensor.single_hole
#print axioms RH.OpenAIERH.Tensor.e8_rung
#print axioms RH.OpenAIERH.absNorm_span_natCast
#print axioms RH.OpenAIERH.eq_span_of_absNorm_eq
#print axioms RH.OpenAIERH.cardinality_ideals_rat
#print axioms RH.OpenAIERH.dedekindZeta_rat
#print axioms RH.OpenAIERH.absNorm_prime
#print axioms RH.OpenAIERH.zeta_ne_zero_of_rat
#print axioms RH.OpenAIERH.CriticalLine.riemannHypothesis
#print axioms RH.OpenAIERH.dirichletCriticalLine_of_heckeCriticalStrip
#print axioms RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine
#print axioms RH.OpenAIERH.riemannHypothesis_of_dirichletCriticalLine
#print axioms RH.OpenAIERH.dedekindZeta_zeros_re_of_criticalLine
#print axioms RH.OpenAIERH.riemannHypothesis
#print axioms RH.OpenAIERH.dirichletCriticalLine_of_nodes
#print axioms RH.OpenAIERH.generalizedRH_of_nodes
#print axioms RH.OpenAIERH.dedekindZeta_criticalLine
#print axioms RH.OpenAIERH.heckeCriticalStrip_of_criticalLine
#print axioms RH.OpenAIERH.artinCriticalStrip_of_criticalLine
#print axioms RH.OpenAIERH.exists_heckeLFunction
#print axioms RH.OpenAIERH.exists_artinLFunction
#print axioms RH.OpenAIERH.Join.bandWeight_eq_charSums
#print axioms RH.OpenAIERH.Join.excess_iff_charSums
#print axioms RH.OpenAIERH.Join.bandPrimes_coprime_of_large
#print axioms RH.OpenAIERH.Join.excess_iff_charSums_of_large
#print axioms RH.OpenAIERH.Tensor.frob_inversion_doubles
#print axioms RH.OpenAIERH.Tensor.photon_frob_torus
#print axioms RH.OpenAIERH.Tensor.e8_frob_torus
#print axioms RH.OpenAIERH.Join.pchar_of_apply_coprime
#print axioms RH.OpenAIERH.Join.pchar_of_injective
#print axioms RH.OpenAIERH.Join.sum_Nt_cyc
#print axioms RH.OpenAIERH.Join.cyc_o
#print axioms RH.OpenAIERH.Join.sumLamChi_of
#print axioms RH.OpenAIERH.Join.gm_cyc_eq
#print axioms RH.OpenAIERH.golden_dedekindZeta_zeros_re_of_criticalLine
#print axioms RH.OpenAIERH.golden_dedekindZeta_zeros_re_of_node
#print axioms RH.OpenAIERH.Tensor.qrGen_eq_V
#print axioms RH.OpenAIERH.Tensor.vecMul_mask_eq
#print axioms RH.OpenAIERH.Tensor.qr_enum_0
#print axioms RH.OpenAIERH.Tensor.qr_enum_1
#print axioms RH.OpenAIERH.Tensor.qr_enum_2
#print axioms RH.OpenAIERH.Tensor.qr_enum_3
#print axioms RH.OpenAIERH.Tensor.qr_enum_4
#print axioms RH.OpenAIERH.Tensor.qr_enum_5
#print axioms RH.OpenAIERH.Tensor.qr_enum_6
#print axioms RH.OpenAIERH.Tensor.qr_enum_7
#print axioms RH.OpenAIERH.Tensor.qr_enum_8
#print axioms RH.OpenAIERH.Tensor.qr_enum_9
#print axioms RH.OpenAIERH.Tensor.qr_enum_10
#print axioms RH.OpenAIERH.Tensor.qr_enum_11
#print axioms RH.OpenAIERH.Tensor.qr_enum_12
#print axioms RH.OpenAIERH.Tensor.qr_enum_13
#print axioms RH.OpenAIERH.Tensor.qr_enum_14
#print axioms RH.OpenAIERH.Tensor.qr_enum_15
#print axioms RH.OpenAIERH.Tensor.qr_enum
#print axioms RH.OpenAIERH.Tensor.qr_no_weight4
#print axioms RH.OpenAIERH.Tensor.frameV_mem
#print axioms RH.OpenAIERH.Tensor.qr_root
#print axioms RH.OpenAIERH.Tensor.liftZ_mem
#print axioms RH.OpenAIERH.Tensor.rank32_lattices_not_isometric
#print axioms RH.OpenAIERH.Join.levelMass_eq
#print axioms RH.OpenAIERH.Join.indicator_eq_powSum
#print axioms RH.OpenAIERH.Join.levelMass_eq_powSum
#print axioms RH.OpenAIERH.Join.levelCount_eq
#print axioms RH.OpenAIERH.Join.sum_rieszPrimes_eq_primeRiesz
#print axioms RH.OpenAIERH.Join.levelRiesz_eq
#print axioms RH.OpenAIERH.Join.sum_range_pow_eq_sum_zpowers
#print axioms RH.OpenAIERH.Join.levelRiesz_eq_zpowers
#print axioms RH.OpenAIERH.Tensor.smul_int_le
#print axioms RH.OpenAIERH.Tensor.sum_blocks_ne_zero
#print axioms RH.OpenAIERH.Tensor.manySite_drop
#print axioms RH.OpenAIERH.Tensor.manySite_drop_singleton
#print axioms RH.OpenAIERH.Tensor.levelZ_manySite
#print axioms RH.OpenAIERH.Tensor.expBot_nonneg
#print axioms RH.OpenAIERH.Tensor.expBot_coe
#print axioms RH.OpenAIERH.Tensor.scaleBot_coe
#print axioms RH.OpenAIERH.Tensor.scaleBot_bot
#print axioms RH.OpenAIERH.Tensor.soft_zero
#print axioms RH.OpenAIERH.Tensor.le_soft
#print axioms RH.OpenAIERH.Tensor.soft_le
#print axioms RH.OpenAIERH.Tensor.price_blocks_singleton
#print axioms RH.OpenAIERH.Tensor.price_blocks_le
#print axioms RH.OpenAIERH.Tensor.le_price_blocks
#print axioms RH.OpenAIERH.Tensor.integer_sum_exceeds_max
#print axioms RH.OpenAIERH.Tensor.price_scalar
#print axioms RH.OpenAIERH.Tensor.real_scalar
#print axioms RH.OpenAIERH.Tensor.log_padic_int
#print axioms RH.OpenAIERH.Tensor.drop_eq
#print axioms RH.OpenAIERH.Tensor.price_drop
#print axioms RH.OpenAIERH.Tensor.sum_factorization_log_le
#print axioms RH.OpenAIERH.Tensor.total_drop_le
#print axioms RH.OpenAIERH.Tensor.levelZ_price
#print axioms RH.OpenAIERH.generalized_riemann_hypothesis_of_dirichletCriticalLine
#print axioms RH.OpenAIERH.Tensor.rmGen_eq
#print axioms RH.OpenAIERH.Tensor.rm_orth
#print axioms RH.OpenAIERH.Tensor.rm_W
#print axioms RH.OpenAIERH.Tensor.rm_gram
#print axioms RH.OpenAIERH.Tensor.rm_inv
#print axioms RH.OpenAIERH.Tensor.rm_recon
#print axioms RH.OpenAIERH.Tensor.rm_U
#print axioms RH.OpenAIERH.Tensor.rm_lattice
#print axioms RH.OpenAIERH.Tensor.qrGen_eq
#print axioms RH.OpenAIERH.Tensor.qr_orth
#print axioms RH.OpenAIERH.Tensor.qr_W
#print axioms RH.OpenAIERH.Tensor.qr_gram
#print axioms RH.OpenAIERH.Tensor.qr_inv
#print axioms RH.OpenAIERH.Tensor.qr_recon
#print axioms RH.OpenAIERH.Tensor.qr_U
#print axioms RH.OpenAIERH.Tensor.qr_lattice
#print axioms RH.OpenAIERH.Tensor.rung32_kerr
#print axioms RH.OpenAIERH.Tensor.rung32_frob_torus
#print axioms RH.OpenAIERH.Tensor.b2z_xor
#print axioms RH.OpenAIERH.Tensor.b2z_eq_one
#print axioms RH.OpenAIERH.Tensor.testBit_wordOfF
#print axioms RH.OpenAIERH.Tensor.rmGenF_eq_mask_mat
#print axioms RH.OpenAIERH.Tensor.rmGenF_eq_mask
#print axioms RH.OpenAIERH.Tensor.vecMul_rm_eq
#print axioms RH.OpenAIERH.Tensor.exists_vecNat
#print axioms RH.OpenAIERH.Tensor.allR_spec
#print axioms RH.OpenAIERH.Tensor.rm_enum_0
#print axioms RH.OpenAIERH.Tensor.rm_enum_1
#print axioms RH.OpenAIERH.Tensor.rm_enum_2
#print axioms RH.OpenAIERH.Tensor.rm_enum_3
#print axioms RH.OpenAIERH.Tensor.rm_enum_4
#print axioms RH.OpenAIERH.Tensor.rm_enum_5
#print axioms RH.OpenAIERH.Tensor.rm_enum_6
#print axioms RH.OpenAIERH.Tensor.rm_enum_7
#print axioms RH.OpenAIERH.Tensor.rm_enum_8
#print axioms RH.OpenAIERH.Tensor.rm_enum_9
#print axioms RH.OpenAIERH.Tensor.rm_enum_10
#print axioms RH.OpenAIERH.Tensor.rm_enum_11
#print axioms RH.OpenAIERH.Tensor.rm_enum_12
#print axioms RH.OpenAIERH.Tensor.rm_enum_13
#print axioms RH.OpenAIERH.Tensor.rm_enum_14
#print axioms RH.OpenAIERH.Tensor.rm_enum_15
#print axioms RH.OpenAIERH.Tensor.rm_enum
#print axioms RH.OpenAIERH.Tensor.card_filter_range
#print axioms RH.OpenAIERH.Tensor.rm_minword_closed
#print axioms RH.OpenAIERH.Tensor.fourthPoint_rm
#print axioms RH.OpenAIERH.Tensor.qr_cert_ok
#print axioms RH.OpenAIERH.Tensor.not_fourthPoint_qr
#print axioms RH.OpenAIERH.Tensor.wtF_comp
#print axioms RH.OpenAIERH.Tensor.rank32_codes_differ
