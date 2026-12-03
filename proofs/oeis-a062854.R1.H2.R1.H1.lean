import OMAReductions.R_oeis_a062854_R1_H2_R1

-- Credit: @Lootheo
-- Finite certification of Dusart's bound on 5393 <= n <= 100000.
-- Explicit prime certificates and rational bounds on logarithms cover 398 intervals.
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace OMA.PrimeCount

lemma log_lower {x b : ℝ} (hb : 0 < b) (hxb : b ≤ x) :
    Real.log b + 2 * (x - b) / (x + b) ≤ Real.log x := by
  have hx : 0 < x := hb.trans_le hxb
  have h := Real.le_log_one_add_of_nonneg
    (show 0 ≤ x / b - 1 by rw [sub_nonneg, le_div_iff₀ hb]; simpa using hxb)
  rw [show 1 + (x / b - 1) = x / b by ring, Real.log_div hx.ne' hb.ne'] at h
  have heq : 2 * (x / b - 1) / (x / b - 1 + 2) = 2 * (x - b) / (x + b) := by
    calc
      _ = (2 * (x - b) / b) / ((x + b) / b) := by
        congr 1 <;> field_simp <;> ring
      _ = _ := div_div_div_cancel_right₀ hb.ne' _ _
  rw [heq] at h
  linarith

lemma log_smooth (a b c : ℕ) :
    (a : ℝ) * 0.6931471803 + b * 1.0986122885 + c * 1.6094379123 ≤
      Real.log ((2 : ℝ)^a * 3^b * 5^c) := by
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg a : (0:ℝ) ≤ a)
  have h3 := mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have h5 := mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (Nat.cast_nonneg c : (0:ℝ) ≤ c)
  linarith

lemma interval (lo hi c n : ℕ) (q : ℝ)
    (hlo : 0 < lo) (hnlo : lo ≤ n) (hnhi : n ≤ hi)
    (hc : c ≤ lo.primeCounting) (hq : q ≤ Real.log lo)
    (hq1 : 1 < q) (hhi : (hi:ℝ) ≤ c * (q - 1)) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hlog : q ≤ Real.log n := hq.trans (Real.log_le_log
    (by exact_mod_cast hlo) (by exact_mod_cast hnlo))
  have hcount : (c:ℝ) ≤ n.primeCounting := by
    exact_mod_cast hc.trans (Nat.monotone_primeCounting hnlo)
  apply (div_le_iff₀ (by linarith : 0 < Real.log (n:ℝ) - 1)).mpr
  have hnhi' : (n:ℝ) ≤ hi := by exact_mod_cast hnhi
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  nlinarith






lemma count_step {a b c : ℕ} (hab : a < b) (hp : Nat.Prime b)
    (hc : c ≤ a.primeCounting) : c + 1 ≤ b.primeCounting := by
  have hmono := Nat.count_monotone Nat.Prime (show a + 1 ≤ b by omega)
  have hsucc := Nat.count_succ_eq_succ_count (p := Nat.Prime) hp
  change c ≤ Nat.count Nat.Prime (a + 1) at hc
  change c + 1 ≤ Nat.count Nat.Prime (b + 1)
  omega

lemma count_list (ps : List ℕ) (a c n : ℕ)
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hl : ∀ p ∈ ps, a < p) (hh : ∀ p ∈ ps, p ≤ n)
    (han : a ≤ n) (hc : c ≤ a.primeCounting) : c + ps.length ≤ n.primeCounting := by
  induction ps generalizing a c with
  | nil => simpa using hc.trans (Nat.monotone_primeCounting han)
  | cons p ps ih =>
    have hp' := (List.forall_mem_cons.mp hp).1
    have hlt := (List.forall_mem_cons.mp hl).1
    have hle := (List.forall_mem_cons.mp hh).1
    have hcp := count_step hlt hp' hc
    have h := ih p (c + 1) (List.pairwise_cons.mp hs).2
      (List.forall_mem_cons.mp hp).2 (List.pairwise_cons.mp hs).1
      (List.forall_mem_cons.mp hh).2 hle hcp
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

lemma cp0 : 0 ≤ Nat.primeCounting 0 := Nat.zero_le _

set_option maxHeartbeats 2000000 in
lemma cp100 : 100 ≤ Nat.primeCounting 541 := by
  exact count_list [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541] 0 0 541
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp0

set_option maxHeartbeats 2000000 in
lemma cp200 : 200 ≤ Nat.primeCounting 1223 := by
  exact count_list [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] 541 100 1223
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp100

set_option maxHeartbeats 2000000 in
lemma cp300 : 300 ≤ Nat.primeCounting 1987 := by
  exact count_list [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987] 1223 200 1987
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp200

set_option maxHeartbeats 2000000 in
lemma cp400 : 400 ≤ Nat.primeCounting 2741 := by
  exact count_list [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741] 1987 300 2741
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp300

set_option maxHeartbeats 2000000 in
lemma cp500 : 500 ≤ Nat.primeCounting 3571 := by
  exact count_list [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571] 2741 400 3571
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp400

set_option maxHeartbeats 2000000 in
lemma cp600 : 600 ≤ Nat.primeCounting 4409 := by
  exact count_list [3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409] 3571 500 4409
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp500

set_option maxHeartbeats 2000000 in
lemma cp700 : 700 ≤ Nat.primeCounting 5279 := by
  exact count_list [4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279] 4409 600 5279
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp600

set_option maxHeartbeats 2000000 in
lemma cp711 : 711 ≤ Nat.primeCounting 5393 := by
  exact count_list [5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393] 5279 700 5393
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp700

set_option maxHeartbeats 2000000 in
lemma cp712 : 712 ≤ Nat.primeCounting 5399 := by
  exact count_list [5399] 5393 711 5399
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp711

set_option maxHeartbeats 2000000 in
lemma cp713 : 713 ≤ Nat.primeCounting 5407 := by
  exact count_list [5407] 5399 712 5407
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp712

set_option maxHeartbeats 2000000 in
lemma cp714 : 714 ≤ Nat.primeCounting 5413 := by
  exact count_list [5413] 5407 713 5413
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp713

set_option maxHeartbeats 2000000 in
lemma cp716 : 716 ≤ Nat.primeCounting 5419 := by
  exact count_list [5417, 5419] 5413 714 5419
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp714

set_option maxHeartbeats 2000000 in
lemma cp719 : 719 ≤ Nat.primeCounting 5441 := by
  exact count_list [5431, 5437, 5441] 5419 716 5441
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp716

set_option maxHeartbeats 2000000 in
lemma cp721 : 721 ≤ Nat.primeCounting 5449 := by
  exact count_list [5443, 5449] 5441 719 5449
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp719

set_option maxHeartbeats 2000000 in
lemma cp725 : 725 ≤ Nat.primeCounting 5483 := by
  exact count_list [5471, 5477, 5479, 5483] 5449 721 5483
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp721

set_option maxHeartbeats 2000000 in
lemma cp728 : 728 ≤ Nat.primeCounting 5507 := by
  exact count_list [5501, 5503, 5507] 5483 725 5507
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp725

set_option maxHeartbeats 2000000 in
lemma cp732 : 732 ≤ Nat.primeCounting 5531 := by
  exact count_list [5519, 5521, 5527, 5531] 5507 728 5531
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp728

set_option maxHeartbeats 2000000 in
lemma cp736 : 736 ≤ Nat.primeCounting 5573 := by
  exact count_list [5557, 5563, 5569, 5573] 5531 732 5573
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp732

set_option maxHeartbeats 2000000 in
lemma cp738 : 738 ≤ Nat.primeCounting 5591 := by
  exact count_list [5581, 5591] 5573 736 5591
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp736

set_option maxHeartbeats 2000000 in
lemma cp739 : 739 ≤ Nat.primeCounting 5623 := by
  exact count_list [5623] 5591 738 5623
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp738

set_option maxHeartbeats 2000000 in
lemma cp741 : 741 ≤ Nat.primeCounting 5641 := by
  exact count_list [5639, 5641] 5623 739 5641
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp739

set_option maxHeartbeats 2000000 in
lemma cp746 : 746 ≤ Nat.primeCounting 5659 := by
  exact count_list [5647, 5651, 5653, 5657, 5659] 5641 741 5659
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp741

set_option maxHeartbeats 2000000 in
lemma cp751 : 751 ≤ Nat.primeCounting 5701 := by
  exact count_list [5669, 5683, 5689, 5693, 5701] 5659 746 5701
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp746

set_option maxHeartbeats 2000000 in
lemma cp756 : 756 ≤ Nat.primeCounting 5743 := by
  exact count_list [5711, 5717, 5737, 5741, 5743] 5701 751 5743
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp751

set_option maxHeartbeats 2000000 in
lemma cp759 : 759 ≤ Nat.primeCounting 5783 := by
  exact count_list [5749, 5779, 5783] 5743 756 5783
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp756

set_option maxHeartbeats 2000000 in
lemma cp763 : 763 ≤ Nat.primeCounting 5813 := by
  exact count_list [5791, 5801, 5807, 5813] 5783 759 5813
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp759

set_option maxHeartbeats 2000000 in
lemma cp769 : 769 ≤ Nat.primeCounting 5851 := by
  exact count_list [5821, 5827, 5839, 5843, 5849, 5851] 5813 763 5851
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp763

set_option maxHeartbeats 2000000 in
lemma cp776 : 776 ≤ Nat.primeCounting 5897 := by
  exact count_list [5857, 5861, 5867, 5869, 5879, 5881, 5897] 5851 769 5897
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp769

set_option maxHeartbeats 2000000 in
lemma cp781 : 781 ≤ Nat.primeCounting 5953 := by
  exact count_list [5903, 5923, 5927, 5939, 5953] 5897 776 5953
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp776

set_option maxHeartbeats 2000000 in
lemma cp784 : 784 ≤ Nat.primeCounting 6007 := by
  exact count_list [5981, 5987, 6007] 5953 781 6007
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp781

set_option maxHeartbeats 2000000 in
lemma cp787 : 787 ≤ Nat.primeCounting 6037 := by
  exact count_list [6011, 6029, 6037] 6007 784 6037
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp784

set_option maxHeartbeats 2000000 in
lemma cp790 : 790 ≤ Nat.primeCounting 6053 := by
  exact count_list [6043, 6047, 6053] 6037 787 6053
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp787

set_option maxHeartbeats 2000000 in
lemma cp795 : 795 ≤ Nat.primeCounting 6091 := by
  exact count_list [6067, 6073, 6079, 6089, 6091] 6053 790 6091
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp790

set_option maxHeartbeats 2000000 in
lemma cp800 : 800 ≤ Nat.primeCounting 6133 := by
  exact count_list [6101, 6113, 6121, 6131, 6133] 6091 795 6133
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp795

set_option maxHeartbeats 2000000 in
lemma cp804 : 804 ≤ Nat.primeCounting 6173 := by
  exact count_list [6143, 6151, 6163, 6173] 6133 800 6173
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp800

set_option maxHeartbeats 2000000 in
lemma cp808 : 808 ≤ Nat.primeCounting 6211 := by
  exact count_list [6197, 6199, 6203, 6211] 6173 804 6211
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp804

set_option maxHeartbeats 2000000 in
lemma cp812 : 812 ≤ Nat.primeCounting 6247 := by
  exact count_list [6217, 6221, 6229, 6247] 6211 808 6247
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp808

set_option maxHeartbeats 2000000 in
lemma cp817 : 817 ≤ Nat.primeCounting 6277 := by
  exact count_list [6257, 6263, 6269, 6271, 6277] 6247 812 6277
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp812

set_option maxHeartbeats 2000000 in
lemma cp824 : 824 ≤ Nat.primeCounting 6329 := by
  exact count_list [6287, 6299, 6301, 6311, 6317, 6323, 6329] 6277 817 6329
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp817

set_option maxHeartbeats 2000000 in
lemma cp833 : 833 ≤ Nat.primeCounting 6389 := by
  exact count_list [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389] 6329 824 6389
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp824

set_option maxHeartbeats 2000000 in
lemma cp838 : 838 ≤ Nat.primeCounting 6451 := by
  exact count_list [6397, 6421, 6427, 6449, 6451] 6389 833 6451
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp833

set_option maxHeartbeats 2000000 in
lemma cp842 : 842 ≤ Nat.primeCounting 6491 := by
  exact count_list [6469, 6473, 6481, 6491] 6451 838 6491
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp838

set_option maxHeartbeats 2000000 in
lemma cp847 : 847 ≤ Nat.primeCounting 6553 := by
  exact count_list [6521, 6529, 6547, 6551, 6553] 6491 842 6553
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp842

set_option maxHeartbeats 2000000 in
lemma cp852 : 852 ≤ Nat.primeCounting 6581 := by
  exact count_list [6563, 6569, 6571, 6577, 6581] 6553 847 6581
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp847

set_option maxHeartbeats 2000000 in
lemma cp856 : 856 ≤ Nat.primeCounting 6637 := by
  exact count_list [6599, 6607, 6619, 6637] 6581 852 6637
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp852

set_option maxHeartbeats 2000000 in
lemma cp860 : 860 ≤ Nat.primeCounting 6673 := by
  exact count_list [6653, 6659, 6661, 6673] 6637 856 6673
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp856

set_option maxHeartbeats 2000000 in
lemma cp866 : 866 ≤ Nat.primeCounting 6709 := by
  exact count_list [6679, 6689, 6691, 6701, 6703, 6709] 6673 860 6709
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp860

set_option maxHeartbeats 2000000 in
lemma cp871 : 871 ≤ Nat.primeCounting 6763 := by
  exact count_list [6719, 6733, 6737, 6761, 6763] 6709 866 6763
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp866

set_option maxHeartbeats 2000000 in
lemma cp876 : 876 ≤ Nat.primeCounting 6803 := by
  exact count_list [6779, 6781, 6791, 6793, 6803] 6763 871 6803
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp871

set_option maxHeartbeats 2000000 in
lemma cp881 : 881 ≤ Nat.primeCounting 6841 := by
  exact count_list [6823, 6827, 6829, 6833, 6841] 6803 876 6841
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp876

set_option maxHeartbeats 2000000 in
lemma cp887 : 887 ≤ Nat.primeCounting 6899 := by
  exact count_list [6857, 6863, 6869, 6871, 6883, 6899] 6841 881 6899
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp881

set_option maxHeartbeats 2000000 in
lemma cp892 : 892 ≤ Nat.primeCounting 6949 := by
  exact count_list [6907, 6911, 6917, 6947, 6949] 6899 887 6949
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp887

set_option maxHeartbeats 2000000 in
lemma cp900 : 900 ≤ Nat.primeCounting 6997 := by
  exact count_list [6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997] 6949 892 6997
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp892

set_option maxHeartbeats 2000000 in
lemma cp908 : 908 ≤ Nat.primeCounting 7069 := by
  exact count_list [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069] 6997 900 7069
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp900

set_option maxHeartbeats 2000000 in
lemma cp914 : 914 ≤ Nat.primeCounting 7129 := by
  exact count_list [7079, 7103, 7109, 7121, 7127, 7129] 7069 908 7129
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp908

set_option maxHeartbeats 2000000 in
lemma cp919 : 919 ≤ Nat.primeCounting 7193 := by
  exact count_list [7151, 7159, 7177, 7187, 7193] 7129 914 7193
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp914

set_option maxHeartbeats 2000000 in
lemma cp926 : 926 ≤ Nat.primeCounting 7243 := by
  exact count_list [7207, 7211, 7213, 7219, 7229, 7237, 7243] 7193 919 7243
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp919

set_option maxHeartbeats 2000000 in
lemma cp930 : 930 ≤ Nat.primeCounting 7297 := by
  exact count_list [7247, 7253, 7283, 7297] 7243 926 7297
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp926

set_option maxHeartbeats 2000000 in
lemma cp935 : 935 ≤ Nat.primeCounting 7333 := by
  exact count_list [7307, 7309, 7321, 7331, 7333] 7297 930 7333
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp930

set_option maxHeartbeats 2000000 in
lemma cp938 : 938 ≤ Nat.primeCounting 7369 := by
  exact count_list [7349, 7351, 7369] 7333 935 7369
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp935

set_option maxHeartbeats 2000000 in
lemma cp941 : 941 ≤ Nat.primeCounting 7417 := by
  exact count_list [7393, 7411, 7417] 7369 938 7417
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp938

set_option maxHeartbeats 2000000 in
lemma cp942 : 942 ≤ Nat.primeCounting 7433 := by
  exact count_list [7433] 7417 941 7433
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp941

set_option maxHeartbeats 2000000 in
lemma cp944 : 944 ≤ Nat.primeCounting 7457 := by
  exact count_list [7451, 7457] 7433 942 7457
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp942

set_option maxHeartbeats 2000000 in
lemma cp945 : 945 ≤ Nat.primeCounting 7459 := by
  exact count_list [7459] 7457 944 7459
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp944

set_option maxHeartbeats 2000000 in
lemma cp947 : 947 ≤ Nat.primeCounting 7481 := by
  exact count_list [7477, 7481] 7459 945 7481
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp945

set_option maxHeartbeats 2000000 in
lemma cp950 : 950 ≤ Nat.primeCounting 7499 := by
  exact count_list [7487, 7489, 7499] 7481 947 7499
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp947

set_option maxHeartbeats 2000000 in
lemma cp953 : 953 ≤ Nat.primeCounting 7523 := by
  exact count_list [7507, 7517, 7523] 7499 950 7523
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp950

set_option maxHeartbeats 2000000 in
lemma cp958 : 958 ≤ Nat.primeCounting 7549 := by
  exact count_list [7529, 7537, 7541, 7547, 7549] 7523 953 7549
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp953

set_option maxHeartbeats 2000000 in
lemma cp965 : 965 ≤ Nat.primeCounting 7591 := by
  exact count_list [7559, 7561, 7573, 7577, 7583, 7589, 7591] 7549 958 7591
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp958

set_option maxHeartbeats 2000000 in
lemma cp971 : 971 ≤ Nat.primeCounting 7649 := by
  exact count_list [7603, 7607, 7621, 7639, 7643, 7649] 7591 965 7649
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp965

set_option maxHeartbeats 2000000 in
lemma cp978 : 978 ≤ Nat.primeCounting 7703 := by
  exact count_list [7669, 7673, 7681, 7687, 7691, 7699, 7703] 7649 971 7703
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp971

set_option maxHeartbeats 2000000 in
lemma cp985 : 985 ≤ Nat.primeCounting 7759 := by
  exact count_list [7717, 7723, 7727, 7741, 7753, 7757, 7759] 7703 978 7759
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp978

set_option maxHeartbeats 2000000 in
lemma cp990 : 990 ≤ Nat.primeCounting 7829 := by
  exact count_list [7789, 7793, 7817, 7823, 7829] 7759 985 7829
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp985

set_option maxHeartbeats 2000000 in
lemma cp997 : 997 ≤ Nat.primeCounting 7883 := by
  exact count_list [7841, 7853, 7867, 7873, 7877, 7879, 7883] 7829 990 7883
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp990

set_option maxHeartbeats 2000000 in
lemma cp1000 : 1000 ≤ Nat.primeCounting 7919 := by
  exact count_list [7901, 7907, 7919] 7883 997 7919
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp997

set_option maxHeartbeats 2000000 in
lemma cp1004 : 1004 ≤ Nat.primeCounting 7949 := by
  exact count_list [7927, 7933, 7937, 7949] 7919 1000 7949
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1000

set_option maxHeartbeats 2000000 in
lemma cp1009 : 1009 ≤ Nat.primeCounting 8011 := by
  exact count_list [7951, 7963, 7993, 8009, 8011] 7949 1004 8011
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1004

set_option maxHeartbeats 2000000 in
lemma cp1013 : 1013 ≤ Nat.primeCounting 8059 := by
  exact count_list [8017, 8039, 8053, 8059] 8011 1009 8059
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1009

set_option maxHeartbeats 2000000 in
lemma cp1018 : 1018 ≤ Nat.primeCounting 8093 := by
  exact count_list [8069, 8081, 8087, 8089, 8093] 8059 1013 8093
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1013

set_option maxHeartbeats 2000000 in
lemma cp1022 : 1022 ≤ Nat.primeCounting 8123 := by
  exact count_list [8101, 8111, 8117, 8123] 8093 1018 8123
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1018

set_option maxHeartbeats 2000000 in
lemma cp1027 : 1027 ≤ Nat.primeCounting 8179 := by
  exact count_list [8147, 8161, 8167, 8171, 8179] 8123 1022 8179
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1022

set_option maxHeartbeats 2000000 in
lemma cp1031 : 1031 ≤ Nat.primeCounting 8221 := by
  exact count_list [8191, 8209, 8219, 8221] 8179 1027 8221
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1027

set_option maxHeartbeats 2000000 in
lemma cp1036 : 1036 ≤ Nat.primeCounting 8263 := by
  exact count_list [8231, 8233, 8237, 8243, 8263] 8221 1031 8263
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1031

set_option maxHeartbeats 2000000 in
lemma cp1042 : 1042 ≤ Nat.primeCounting 8297 := by
  exact count_list [8269, 8273, 8287, 8291, 8293, 8297] 8263 1036 8297
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1036

set_option maxHeartbeats 2000000 in
lemma cp1047 : 1047 ≤ Nat.primeCounting 8363 := by
  exact count_list [8311, 8317, 8329, 8353, 8363] 8297 1042 8363
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1042

set_option maxHeartbeats 2000000 in
lemma cp1051 : 1051 ≤ Nat.primeCounting 8389 := by
  exact count_list [8369, 8377, 8387, 8389] 8363 1047 8389
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1047

set_option maxHeartbeats 2000000 in
lemma cp1057 : 1057 ≤ Nat.primeCounting 8447 := by
  exact count_list [8419, 8423, 8429, 8431, 8443, 8447] 8389 1051 8447
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1051

set_option maxHeartbeats 2000000 in
lemma cp1060 : 1060 ≤ Nat.primeCounting 8501 := by
  exact count_list [8461, 8467, 8501] 8447 1057 8501
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1057

set_option maxHeartbeats 2000000 in
lemma cp1063 : 1063 ≤ Nat.primeCounting 8527 := by
  exact count_list [8513, 8521, 8527] 8501 1060 8527
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1060

set_option maxHeartbeats 2000000 in
lemma cp1066 : 1066 ≤ Nat.primeCounting 8543 := by
  exact count_list [8537, 8539, 8543] 8527 1063 8543
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1063

set_option maxHeartbeats 2000000 in
lemma cp1069 : 1069 ≤ Nat.primeCounting 8581 := by
  exact count_list [8563, 8573, 8581] 8543 1066 8581
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1066

set_option maxHeartbeats 2000000 in
lemma cp1072 : 1072 ≤ Nat.primeCounting 8609 := by
  exact count_list [8597, 8599, 8609] 8581 1069 8609
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1069

set_option maxHeartbeats 2000000 in
lemma cp1076 : 1076 ≤ Nat.primeCounting 8641 := by
  exact count_list [8623, 8627, 8629, 8641] 8609 1072 8641
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1072

set_option maxHeartbeats 2000000 in
lemma cp1080 : 1080 ≤ Nat.primeCounting 8677 := by
  exact count_list [8647, 8663, 8669, 8677] 8641 1076 8677
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1076

set_option maxHeartbeats 2000000 in
lemma cp1086 : 1086 ≤ Nat.primeCounting 8713 := by
  exact count_list [8681, 8689, 8693, 8699, 8707, 8713] 8677 1080 8713
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1080

set_option maxHeartbeats 2000000 in
lemma cp1093 : 1093 ≤ Nat.primeCounting 8761 := by
  exact count_list [8719, 8731, 8737, 8741, 8747, 8753, 8761] 8713 1086 8761
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1086

set_option maxHeartbeats 2000000 in
lemma cp1100 : 1100 ≤ Nat.primeCounting 8831 := by
  exact count_list [8779, 8783, 8803, 8807, 8819, 8821, 8831] 8761 1093 8831
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1093

set_option maxHeartbeats 2000000 in
lemma cp1108 : 1108 ≤ Nat.primeCounting 8893 := by
  exact count_list [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893] 8831 1100 8893
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1100

set_option maxHeartbeats 2000000 in
lemma cp1114 : 1114 ≤ Nat.primeCounting 8963 := by
  exact count_list [8923, 8929, 8933, 8941, 8951, 8963] 8893 1108 8963
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1108

set_option maxHeartbeats 2000000 in
lemma cp1121 : 1121 ≤ Nat.primeCounting 9013 := by
  exact count_list [8969, 8971, 8999, 9001, 9007, 9011, 9013] 8963 1114 9013
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1114

set_option maxHeartbeats 2000000 in
lemma cp1127 : 1127 ≤ Nat.primeCounting 9067 := by
  exact count_list [9029, 9041, 9043, 9049, 9059, 9067] 9013 1121 9067
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1121

set_option maxHeartbeats 2000000 in
lemma cp1133 : 1133 ≤ Nat.primeCounting 9137 := by
  exact count_list [9091, 9103, 9109, 9127, 9133, 9137] 9067 1127 9137
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1127

set_option maxHeartbeats 2000000 in
lemma cp1140 : 1140 ≤ Nat.primeCounting 9199 := by
  exact count_list [9151, 9157, 9161, 9173, 9181, 9187, 9199] 9137 1133 9199
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1133

set_option maxHeartbeats 2000000 in
lemma cp1147 : 1147 ≤ Nat.primeCounting 9257 := by
  exact count_list [9203, 9209, 9221, 9227, 9239, 9241, 9257] 9199 1140 9257
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1140

set_option maxHeartbeats 2000000 in
lemma cp1154 : 1154 ≤ Nat.primeCounting 9323 := by
  exact count_list [9277, 9281, 9283, 9293, 9311, 9319, 9323] 9257 1147 9323
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1147

set_option maxHeartbeats 2000000 in
lemma cp1161 : 1161 ≤ Nat.primeCounting 9391 := by
  exact count_list [9337, 9341, 9343, 9349, 9371, 9377, 9391] 9323 1154 9391
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1154

set_option maxHeartbeats 2000000 in
lemma cp1170 : 1170 ≤ Nat.primeCounting 9439 := by
  exact count_list [9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439] 9391 1161 9439
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1161

set_option maxHeartbeats 2000000 in
lemma cp1181 : 1181 ≤ Nat.primeCounting 9539 := by
  exact count_list [9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539] 9439 1170 9539
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1170

set_option maxHeartbeats 2000000 in
lemma cp1190 : 1190 ≤ Nat.primeCounting 9631 := by
  exact count_list [9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631] 9539 1181 9631
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1181

set_option maxHeartbeats 2000000 in
lemma cp1199 : 1199 ≤ Nat.primeCounting 9721 := by
  exact count_list [9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721] 9631 1190 9721
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1190

set_option maxHeartbeats 2000000 in
lemma cp1200 : 1200 ≤ Nat.primeCounting 9733 := by
  exact count_list [9733] 9721 1199 9733
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1199

set_option maxHeartbeats 2000000 in
lemma cp1210 : 1210 ≤ Nat.primeCounting 9811 := by
  exact count_list [9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811] 9733 1200 9811
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1200

set_option maxHeartbeats 2000000 in
lemma cp1222 : 1222 ≤ Nat.primeCounting 9907 := by
  exact count_list [9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907] 9811 1210 9907
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1210

set_option maxHeartbeats 2000000 in
lemma cp1231 : 1231 ≤ Nat.primeCounting 10009 := by
  exact count_list [9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009] 9907 1222 10009
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1222

set_option maxHeartbeats 2000000 in
lemma cp1241 : 1241 ≤ Nat.primeCounting 10103 := by
  exact count_list [10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103] 10009 1231 10103
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1231

set_option maxHeartbeats 2000000 in
lemma cp1252 : 1252 ≤ Nat.primeCounting 10193 := by
  exact count_list [10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193] 10103 1241 10193
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1241

set_option maxHeartbeats 2000000 in
lemma cp1264 : 1264 ≤ Nat.primeCounting 10303 := by
  exact count_list [10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303] 10193 1252 10303
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1252

set_option maxHeartbeats 2000000 in
lemma cp1274 : 1274 ≤ Nat.primeCounting 10399 := by
  exact count_list [10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399] 10303 1264 10399
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1264

set_option maxHeartbeats 2000000 in
lemma cp1285 : 1285 ≤ Nat.primeCounting 10501 := by
  exact count_list [10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501] 10399 1274 10501
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1274

set_option maxHeartbeats 2000000 in
lemma cp1295 : 1295 ≤ Nat.primeCounting 10613 := by
  exact count_list [10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613] 10501 1285 10613
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1285

set_option maxHeartbeats 2000000 in
lemma cp1300 : 1300 ≤ Nat.primeCounting 10657 := by
  exact count_list [10627, 10631, 10639, 10651, 10657] 10613 1295 10657
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1295

set_option maxHeartbeats 2000000 in
lemma cp1305 : 1305 ≤ Nat.primeCounting 10709 := by
  exact count_list [10663, 10667, 10687, 10691, 10709] 10657 1300 10709
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1300

set_option maxHeartbeats 2000000 in
lemma cp1315 : 1315 ≤ Nat.primeCounting 10799 := by
  exact count_list [10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799] 10709 1305 10799
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1305

set_option maxHeartbeats 2000000 in
lemma cp1325 : 1325 ≤ Nat.primeCounting 10891 := by
  exact count_list [10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891] 10799 1315 10891
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1315

set_option maxHeartbeats 2000000 in
lemma cp1335 : 1335 ≤ Nat.primeCounting 10993 := by
  exact count_list [10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993] 10891 1325 10993
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1325

set_option maxHeartbeats 2000000 in
lemma cp1344 : 1344 ≤ Nat.primeCounting 11087 := by
  exact count_list [11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087] 10993 1335 11087
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1335

set_option maxHeartbeats 2000000 in
lemma cp1354 : 1354 ≤ Nat.primeCounting 11173 := by
  exact count_list [11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173] 11087 1344 11173
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1344

set_option maxHeartbeats 2000000 in
lemma cp1362 : 1362 ≤ Nat.primeCounting 11261 := by
  exact count_list [11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261] 11173 1354 11261
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1354

set_option maxHeartbeats 2000000 in
lemma cp1370 : 1370 ≤ Nat.primeCounting 11329 := by
  exact count_list [11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329] 11261 1362 11329
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1362

set_option maxHeartbeats 2000000 in
lemma cp1377 : 1377 ≤ Nat.primeCounting 11411 := by
  exact count_list [11351, 11353, 11369, 11383, 11393, 11399, 11411] 11329 1370 11411
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1370

set_option maxHeartbeats 2000000 in
lemma cp1385 : 1385 ≤ Nat.primeCounting 11489 := by
  exact count_list [11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489] 11411 1377 11489
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1377

set_option maxHeartbeats 2000000 in
lemma cp1392 : 1392 ≤ Nat.primeCounting 11551 := by
  exact count_list [11491, 11497, 11503, 11519, 11527, 11549, 11551] 11489 1385 11551
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1385

set_option maxHeartbeats 2000000 in
lemma cp1398 : 1398 ≤ Nat.primeCounting 11621 := by
  exact count_list [11579, 11587, 11593, 11597, 11617, 11621] 11551 1392 11621
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1392

set_option maxHeartbeats 2000000 in
lemma cp1400 : 1400 ≤ Nat.primeCounting 11657 := by
  exact count_list [11633, 11657] 11621 1398 11657
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1398

set_option maxHeartbeats 2000000 in
lemma cp1403 : 1403 ≤ Nat.primeCounting 11689 := by
  exact count_list [11677, 11681, 11689] 11657 1400 11689
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1400

set_option maxHeartbeats 2000000 in
lemma cp1408 : 1408 ≤ Nat.primeCounting 11731 := by
  exact count_list [11699, 11701, 11717, 11719, 11731] 11689 1403 11731
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1403

set_option maxHeartbeats 2000000 in
lemma cp1412 : 1412 ≤ Nat.primeCounting 11783 := by
  exact count_list [11743, 11777, 11779, 11783] 11731 1408 11783
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1408

set_option maxHeartbeats 2000000 in
lemma cp1417 : 1417 ≤ Nat.primeCounting 11821 := by
  exact count_list [11789, 11801, 11807, 11813, 11821] 11783 1412 11821
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1412

set_option maxHeartbeats 2000000 in
lemma cp1423 : 1423 ≤ Nat.primeCounting 11867 := by
  exact count_list [11827, 11831, 11833, 11839, 11863, 11867] 11821 1417 11867
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1417

set_option maxHeartbeats 2000000 in
lemma cp1429 : 1429 ≤ Nat.primeCounting 11927 := by
  exact count_list [11887, 11897, 11903, 11909, 11923, 11927] 11867 1423 11927
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1423

set_option maxHeartbeats 2000000 in
lemma cp1437 : 1437 ≤ Nat.primeCounting 11981 := by
  exact count_list [11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981] 11927 1429 11981
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1429

set_option maxHeartbeats 2000000 in
lemma cp1444 : 1444 ≤ Nat.primeCounting 12049 := by
  exact count_list [11987, 12007, 12011, 12037, 12041, 12043, 12049] 11981 1437 12049
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1437

set_option maxHeartbeats 2000000 in
lemma cp1452 : 1452 ≤ Nat.primeCounting 12119 := by
  exact count_list [12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119] 12049 1444 12119
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1444

set_option maxHeartbeats 2000000 in
lemma cp1458 : 1458 ≤ Nat.primeCounting 12197 := by
  exact count_list [12143, 12149, 12157, 12161, 12163, 12197] 12119 1452 12197
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1452

set_option maxHeartbeats 2000000 in
lemma cp1465 : 1465 ≤ Nat.primeCounting 12253 := by
  exact count_list [12203, 12211, 12227, 12239, 12241, 12251, 12253] 12197 1458 12253
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1458

set_option maxHeartbeats 2000000 in
lemma cp1472 : 1472 ≤ Nat.primeCounting 12323 := by
  exact count_list [12263, 12269, 12277, 12281, 12289, 12301, 12323] 12253 1465 12323
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1465

set_option maxHeartbeats 2000000 in
lemma cp1479 : 1479 ≤ Nat.primeCounting 12391 := by
  exact count_list [12329, 12343, 12347, 12373, 12377, 12379, 12391] 12323 1472 12391
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1472

set_option maxHeartbeats 2000000 in
lemma cp1487 : 1487 ≤ Nat.primeCounting 12457 := by
  exact count_list [12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457] 12391 1479 12457
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1479

set_option maxHeartbeats 2000000 in
lemma cp1496 : 1496 ≤ Nat.primeCounting 12527 := by
  exact count_list [12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527] 12457 1487 12527
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1487

set_option maxHeartbeats 2000000 in
lemma cp1500 : 1500 ≤ Nat.primeCounting 12553 := by
  exact count_list [12539, 12541, 12547, 12553] 12527 1496 12553
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1496

set_option maxHeartbeats 2000000 in
lemma cp1508 : 1508 ≤ Nat.primeCounting 12619 := by
  exact count_list [12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619] 12553 1500 12619
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1500

set_option maxHeartbeats 2000000 in
lemma cp1519 : 1519 ≤ Nat.primeCounting 12721 := by
  exact count_list [12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721] 12619 1508 12721
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1508

set_option maxHeartbeats 2000000 in
lemma cp1530 : 1530 ≤ Nat.primeCounting 12829 := by
  exact count_list [12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829] 12721 1519 12829
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1519

set_option maxHeartbeats 2000000 in
lemma cp1541 : 1541 ≤ Nat.primeCounting 12941 := by
  exact count_list [12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941] 12829 1530 12941
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1530

set_option maxHeartbeats 2000000 in
lemma cp1555 : 1555 ≤ Nat.primeCounting 13049 := by
  exact count_list [12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049] 12941 1541 13049
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1541

set_option maxHeartbeats 2000000 in
lemma cp1568 : 1568 ≤ Nat.primeCounting 13177 := by
  exact count_list [13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177] 13049 1555 13177
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1555

set_option maxHeartbeats 2000000 in
lemma cp1579 : 1579 ≤ Nat.primeCounting 13297 := by
  exact count_list [13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297] 13177 1568 13297
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1568

set_option maxHeartbeats 2000000 in
lemma cp1590 : 1590 ≤ Nat.primeCounting 13411 := by
  exact count_list [13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411] 13297 1579 13411
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1579

set_option maxHeartbeats 2000000 in
lemma cp1600 : 1600 ≤ Nat.primeCounting 13499 := by
  exact count_list [13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499] 13411 1590 13499
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1590

set_option maxHeartbeats 2000000 in
lemma cp1601 : 1601 ≤ Nat.primeCounting 13513 := by
  exact count_list [13513] 13499 1600 13513
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1600

set_option maxHeartbeats 2000000 in
lemma cp1611 : 1611 ≤ Nat.primeCounting 13627 := by
  exact count_list [13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627] 13513 1601 13627
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1601

set_option maxHeartbeats 2000000 in
lemma cp1624 : 1624 ≤ Nat.primeCounting 13723 := by
  exact count_list [13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723] 13627 1611 13723
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1611

set_option maxHeartbeats 2000000 in
lemma cp1636 : 1636 ≤ Nat.primeCounting 13841 := by
  exact count_list [13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841] 13723 1624 13841
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1624

set_option maxHeartbeats 2000000 in
lemma cp1649 : 1649 ≤ Nat.primeCounting 13963 := by
  exact count_list [13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963] 13841 1636 13963
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1636

set_option maxHeartbeats 2000000 in
lemma cp1662 : 1662 ≤ Nat.primeCounting 14087 := by
  exact count_list [13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087] 13963 1649 14087
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1649

set_option maxHeartbeats 2000000 in
lemma cp1671 : 1671 ≤ Nat.primeCounting 14207 := by
  exact count_list [14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207] 14087 1662 14207
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1662

set_option maxHeartbeats 2000000 in
lemma cp1678 : 1678 ≤ Nat.primeCounting 14303 := by
  exact count_list [14221, 14243, 14249, 14251, 14281, 14293, 14303] 14207 1671 14303
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1671

set_option maxHeartbeats 2000000 in
lemma cp1684 : 1684 ≤ Nat.primeCounting 14369 := by
  exact count_list [14321, 14323, 14327, 14341, 14347, 14369] 14303 1678 14369
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1678

set_option maxHeartbeats 2000000 in
lemma cp1693 : 1693 ≤ Nat.primeCounting 14437 := by
  exact count_list [14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437] 14369 1684 14437
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1684

set_option maxHeartbeats 2000000 in
lemma cp1700 : 1700 ≤ Nat.primeCounting 14519 := by
  exact count_list [14447, 14449, 14461, 14479, 14489, 14503, 14519] 14437 1693 14519
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1693

set_option maxHeartbeats 2000000 in
lemma cp1709 : 1709 ≤ Nat.primeCounting 14591 := by
  exact count_list [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591] 14519 1700 14591
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1700

set_option maxHeartbeats 2000000 in
lemma cp1718 : 1718 ≤ Nat.primeCounting 14669 := by
  exact count_list [14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669] 14591 1709 14669
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1709

set_option maxHeartbeats 2000000 in
lemma cp1729 : 1729 ≤ Nat.primeCounting 14759 := by
  exact count_list [14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759] 14669 1718 14759
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1718

set_option maxHeartbeats 2000000 in
lemma cp1742 : 1742 ≤ Nat.primeCounting 14869 := by
  exact count_list [14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869] 14759 1729 14869
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1729

set_option maxHeartbeats 2000000 in
lemma cp1754 : 1754 ≤ Nat.primeCounting 14983 := by
  exact count_list [14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983] 14869 1742 14983
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1742

set_option maxHeartbeats 2000000 in
lemma cp1765 : 1765 ≤ Nat.primeCounting 15107 := by
  exact count_list [15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107] 14983 1754 15107
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1754

set_option maxHeartbeats 2000000 in
lemma cp1776 : 1776 ≤ Nat.primeCounting 15217 := by
  exact count_list [15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217] 15107 1765 15217
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1765

set_option maxHeartbeats 2000000 in
lemma cp1790 : 1790 ≤ Nat.primeCounting 15319 := by
  exact count_list [15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319] 15217 1776 15319
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1776

set_option maxHeartbeats 2000000 in
lemma cp1800 : 1800 ≤ Nat.primeCounting 15401 := by
  exact count_list [15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401] 15319 1790 15401
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1790

set_option maxHeartbeats 2000000 in
lemma cp1806 : 1806 ≤ Nat.primeCounting 15461 := by
  exact count_list [15413, 15427, 15439, 15443, 15451, 15461] 15401 1800 15461
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1800

set_option maxHeartbeats 2000000 in
lemma cp1820 : 1820 ≤ Nat.primeCounting 15607 := by
  exact count_list [15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607] 15461 1806 15607
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1806

set_option maxHeartbeats 2000000 in
lemma cp1837 : 1837 ≤ Nat.primeCounting 15749 := by
  exact count_list [15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749] 15607 1820 15749
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1820

set_option maxHeartbeats 2000000 in
lemma cp1855 : 1855 ≤ Nat.primeCounting 15913 := by
  exact count_list [15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913] 15749 1837 15913
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1837

set_option maxHeartbeats 2000000 in
lemma cp1873 : 1873 ≤ Nat.primeCounting 16091 := by
  exact count_list [15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091] 15913 1855 16091
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1855

set_option maxHeartbeats 2000000 in
lemma cp1890 : 1890 ≤ Nat.primeCounting 16267 := by
  exact count_list [16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267] 16091 1873 16267
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1873

set_option maxHeartbeats 2000000 in
lemma cp1900 : 1900 ≤ Nat.primeCounting 16381 := by
  exact count_list [16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381] 16267 1890 16381
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1890

set_option maxHeartbeats 2000000 in
lemma cp1905 : 1905 ≤ Nat.primeCounting 16433 := by
  exact count_list [16411, 16417, 16421, 16427, 16433] 16381 1900 16433
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1900

set_option maxHeartbeats 2000000 in
lemma cp1919 : 1919 ≤ Nat.primeCounting 16573 := by
  exact count_list [16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573] 16433 1905 16573
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1905

set_option maxHeartbeats 2000000 in
lemma cp1933 : 1933 ≤ Nat.primeCounting 16703 := by
  exact count_list [16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703] 16573 1919 16703
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1919

set_option maxHeartbeats 2000000 in
lemma cp1944 : 1944 ≤ Nat.primeCounting 16843 := by
  exact count_list [16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843] 16703 1933 16843
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1933

set_option maxHeartbeats 2000000 in
lemma cp1956 : 1956 ≤ Nat.primeCounting 16963 := by
  exact count_list [16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963] 16843 1944 16963
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1944

set_option maxHeartbeats 2000000 in
lemma cp1970 : 1970 ≤ Nat.primeCounting 17093 := by
  exact count_list [16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093] 16963 1956 17093
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1956

set_option maxHeartbeats 2000000 in
lemma cp1984 : 1984 ≤ Nat.primeCounting 17231 := by
  exact count_list [17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231] 17093 1970 17231
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1970

set_option maxHeartbeats 2000000 in
lemma cp1996 : 1996 ≤ Nat.primeCounting 17359 := by
  exact count_list [17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359] 17231 1984 17359
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1984

set_option maxHeartbeats 2000000 in
lemma cp2000 : 2000 ≤ Nat.primeCounting 17389 := by
  exact count_list [17377, 17383, 17387, 17389] 17359 1996 17389
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp1996

set_option maxHeartbeats 2000000 in
lemma cp2012 : 2012 ≤ Nat.primeCounting 17489 := by
  exact count_list [17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489] 17389 2000 17489
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2000

set_option maxHeartbeats 2000000 in
lemma cp2027 : 2027 ≤ Nat.primeCounting 17627 := by
  exact count_list [17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627] 17489 2012 17627
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2012

set_option maxHeartbeats 2000000 in
lemma cp2042 : 2042 ≤ Nat.primeCounting 17791 := by
  exact count_list [17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791] 17627 2027 17791
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2027

set_option maxHeartbeats 2000000 in
lemma cp2057 : 2057 ≤ Nat.primeCounting 17939 := by
  exact count_list [17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939] 17791 2042 17939
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2042

set_option maxHeartbeats 2000000 in
lemma cp2073 : 2073 ≤ Nat.primeCounting 18089 := by
  exact count_list [17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089] 17939 2057 18089
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2057

set_option maxHeartbeats 2000000 in
lemma cp2090 : 2090 ≤ Nat.primeCounting 18233 := by
  exact count_list [18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233] 18089 2073 18233
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2073

set_option maxHeartbeats 2000000 in
lemma cp2100 : 2100 ≤ Nat.primeCounting 18313 := by
  exact count_list [18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313] 18233 2090 18313
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2090

set_option maxHeartbeats 2000000 in
lemma cp2109 : 2109 ≤ Nat.primeCounting 18413 := by
  exact count_list [18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413] 18313 2100 18413
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2100

set_option maxHeartbeats 2000000 in
lemma cp2128 : 2128 ≤ Nat.primeCounting 18593 := by
  exact count_list [18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593] 18413 2109 18593
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2109

set_option maxHeartbeats 2000000 in
lemma cp2144 : 2144 ≤ Nat.primeCounting 18793 := by
  exact count_list [18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793] 18593 2128 18793
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2128

set_option maxHeartbeats 2000000 in
lemma cp2155 : 2155 ≤ Nat.primeCounting 18947 := by
  exact count_list [18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947] 18793 2144 18947
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2144

set_option maxHeartbeats 2000000 in
lemma cp2165 : 2165 ≤ Nat.primeCounting 19069 := by
  exact count_list [18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069] 18947 2155 19069
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2155

set_option maxHeartbeats 2000000 in
lemma cp2174 : 2174 ≤ Nat.primeCounting 19163 := by
  exact count_list [19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163] 19069 2165 19163
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2165

set_option maxHeartbeats 2000000 in
lemma cp2184 : 2184 ≤ Nat.primeCounting 19259 := by
  exact count_list [19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259] 19163 2174 19259
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2174

set_option maxHeartbeats 2000000 in
lemma cp2191 : 2191 ≤ Nat.primeCounting 19333 := by
  exact count_list [19267, 19273, 19289, 19301, 19309, 19319, 19333] 19259 2184 19333
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2184

set_option maxHeartbeats 2000000 in
lemma cp2200 : 2200 ≤ Nat.primeCounting 19423 := by
  exact count_list [19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423] 19333 2191 19423
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2191

set_option maxHeartbeats 2000000 in
lemma cp2203 : 2203 ≤ Nat.primeCounting 19433 := by
  exact count_list [19427, 19429, 19433] 19423 2200 19433
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2200

set_option maxHeartbeats 2000000 in
lemma cp2217 : 2217 ≤ Nat.primeCounting 19543 := by
  exact count_list [19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543] 19433 2203 19543
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2203

set_option maxHeartbeats 2000000 in
lemma cp2228 : 2228 ≤ Nat.primeCounting 19687 := by
  exact count_list [19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687] 19543 2217 19687
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2217

set_option maxHeartbeats 2000000 in
lemma cp2241 : 2241 ≤ Nat.primeCounting 19801 := by
  exact count_list [19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801] 19687 2228 19801
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2228

set_option maxHeartbeats 2000000 in
lemma cp2253 : 2253 ≤ Nat.primeCounting 19927 := by
  exact count_list [19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927] 19801 2241 19927
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2241

set_option maxHeartbeats 2000000 in
lemma cp2268 : 2268 ≤ Nat.primeCounting 20051 := by
  exact count_list [19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051] 19927 2253 20051
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2253

set_option maxHeartbeats 2000000 in
lemma cp2284 : 2284 ≤ Nat.primeCounting 20183 := by
  exact count_list [20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183] 20051 2268 20183
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2268

set_option maxHeartbeats 2000000 in
lemma cp2300 : 2300 ≤ Nat.primeCounting 20357 := by
  exact count_list [20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357] 20183 2284 20357
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2284

set_option maxHeartbeats 2000000 in
lemma cp2301 : 2301 ≤ Nat.primeCounting 20359 := by
  exact count_list [20359] 20357 2300 20359
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2300

set_option maxHeartbeats 2000000 in
lemma cp2316 : 2316 ≤ Nat.primeCounting 20521 := by
  exact count_list [20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521] 20359 2301 20521
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2301

set_option maxHeartbeats 2000000 in
lemma cp2329 : 2329 ≤ Nat.primeCounting 20681 := by
  exact count_list [20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681] 20521 2316 20681
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2316

set_option maxHeartbeats 2000000 in
lemma cp2344 : 2344 ≤ Nat.primeCounting 20809 := by
  exact count_list [20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809] 20681 2329 20809
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2329

set_option maxHeartbeats 2000000 in
lemma cp2358 : 2358 ≤ Nat.primeCounting 20963 := by
  exact count_list [20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963] 20809 2344 20963
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2344

set_option maxHeartbeats 2000000 in
lemma cp2372 : 2372 ≤ Nat.primeCounting 21101 := by
  exact count_list [20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101] 20963 2358 21101
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2358

set_option maxHeartbeats 2000000 in
lemma cp2388 : 2388 ≤ Nat.primeCounting 21247 := by
  exact count_list [21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247] 21101 2372 21247
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2372

set_option maxHeartbeats 2000000 in
lemma cp2400 : 2400 ≤ Nat.primeCounting 21383 := by
  exact count_list [21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383] 21247 2388 21383
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2388

set_option maxHeartbeats 2000000 in
lemma cp2403 : 2403 ≤ Nat.primeCounting 21401 := by
  exact count_list [21391, 21397, 21401] 21383 2400 21401
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2400

set_option maxHeartbeats 2000000 in
lemma cp2419 : 2419 ≤ Nat.primeCounting 21559 := by
  exact count_list [21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559] 21401 2403 21559
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2403

set_option maxHeartbeats 2000000 in
lemma cp2436 : 2436 ≤ Nat.primeCounting 21713 := by
  exact count_list [21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713] 21559 2419 21713
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2419

set_option maxHeartbeats 2000000 in
lemma cp2455 : 2455 ≤ Nat.primeCounting 21881 := by
  exact count_list [21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881] 21713 2436 21881
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2436

set_option maxHeartbeats 2000000 in
lemma cp2475 : 2475 ≤ Nat.primeCounting 22079 := by
  exact count_list [21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079] 21881 2455 22079
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2455

set_option maxHeartbeats 2000000 in
lemma cp2496 : 2496 ≤ Nat.primeCounting 22279 := by
  exact count_list [22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279] 22079 2475 22279
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2475

set_option maxHeartbeats 2000000 in
lemma cp2500 : 2500 ≤ Nat.primeCounting 22307 := by
  exact count_list [22283, 22291, 22303, 22307] 22279 2496 22307
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2496

set_option maxHeartbeats 2000000 in
lemma cp2515 : 2515 ≤ Nat.primeCounting 22483 := by
  exact count_list [22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483] 22307 2500 22483
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2500

set_option maxHeartbeats 2000000 in
lemma cp2533 : 2533 ≤ Nat.primeCounting 22679 := by
  exact count_list [22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679] 22483 2515 22679
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2515

set_option maxHeartbeats 2000000 in
lemma cp2554 : 2554 ≤ Nat.primeCounting 22871 := by
  exact count_list [22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871] 22679 2533 22871
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2533

set_option maxHeartbeats 2000000 in
lemma cp2578 : 2578 ≤ Nat.primeCounting 23081 := by
  exact count_list [22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081] 22871 2554 23081
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2554

set_option maxHeartbeats 2000000 in
lemma cp2600 : 2600 ≤ Nat.primeCounting 23321 := by
  exact count_list [23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321] 23081 2578 23321
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2578

set_option maxHeartbeats 2000000 in
lemma cp2618 : 2618 ≤ Nat.primeCounting 23549 := by
  exact count_list [23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549] 23321 2600 23549
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2600

set_option maxHeartbeats 2000000 in
lemma cp2638 : 2638 ≤ Nat.primeCounting 23719 := by
  exact count_list [23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719] 23549 2618 23719
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2618

set_option maxHeartbeats 2000000 in
lemma cp2663 : 2663 ≤ Nat.primeCounting 23929 := by
  exact count_list [23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929] 23719 2638 23929
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2638

set_option maxHeartbeats 2000000 in
lemma cp2692 : 2692 ≤ Nat.primeCounting 24181 := by
  exact count_list [23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181] 23929 2663 24181
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2663

set_option maxHeartbeats 2000000 in
lemma cp2700 : 2700 ≤ Nat.primeCounting 24281 := by
  exact count_list [24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281] 24181 2692 24281
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2692

set_option maxHeartbeats 2000000 in
lemma cp2717 : 2717 ≤ Nat.primeCounting 24481 := by
  exact count_list [24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481] 24281 2700 24481
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2700

set_option maxHeartbeats 2000000 in
lemma cp2737 : 2737 ≤ Nat.primeCounting 24733 := by
  exact count_list [24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733] 24481 2717 24733
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2717

set_option maxHeartbeats 2000000 in
lemma cp2756 : 2756 ≤ Nat.primeCounting 24943 := by
  exact count_list [24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943] 24733 2737 24943
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2737

set_option maxHeartbeats 2000000 in
lemma cp2775 : 2775 ≤ Nat.primeCounting 25147 := by
  exact count_list [24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147] 24943 2756 25147
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2756

set_option maxHeartbeats 2000000 in
lemma cp2795 : 2795 ≤ Nat.primeCounting 25343 := by
  exact count_list [25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343] 25147 2775 25343
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2775

set_option maxHeartbeats 2000000 in
lemma cp2800 : 2800 ≤ Nat.primeCounting 25391 := by
  exact count_list [25349, 25357, 25367, 25373, 25391] 25343 2795 25391
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2795

set_option maxHeartbeats 2000000 in
lemma cp2813 : 2813 ≤ Nat.primeCounting 25541 := by
  exact count_list [25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541] 25391 2800 25541
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2800

set_option maxHeartbeats 2000000 in
lemma cp2833 : 2833 ≤ Nat.primeCounting 25733 := by
  exact count_list [25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733] 25541 2813 25733
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2813

set_option maxHeartbeats 2000000 in
lemma cp2853 : 2853 ≤ Nat.primeCounting 25933 := by
  exact count_list [25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933] 25733 2833 25933
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2833

set_option maxHeartbeats 2000000 in
lemma cp2873 : 2873 ≤ Nat.primeCounting 26141 := by
  exact count_list [25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141] 25933 2853 26141
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2853

set_option maxHeartbeats 2000000 in
lemma cp2895 : 2895 ≤ Nat.primeCounting 26347 := by
  exact count_list [26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347] 26141 2873 26347
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2873

set_option maxHeartbeats 2000000 in
lemma cp2900 : 2900 ≤ Nat.primeCounting 26399 := by
  exact count_list [26357, 26371, 26387, 26393, 26399] 26347 2895 26399
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2895

set_option maxHeartbeats 2000000 in
lemma cp2916 : 2916 ≤ Nat.primeCounting 26573 := by
  exact count_list [26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573] 26399 2900 26573
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2900

set_option maxHeartbeats 2000000 in
lemma cp2939 : 2939 ≤ Nat.primeCounting 26783 := by
  exact count_list [26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783] 26573 2916 26783
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2916

set_option maxHeartbeats 2000000 in
lemma cp2963 : 2963 ≤ Nat.primeCounting 27017 := by
  exact count_list [26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017] 26783 2939 27017
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2939

set_option maxHeartbeats 2000000 in
lemma cp2985 : 2985 ≤ Nat.primeCounting 27271 := by
  exact count_list [27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271] 27017 2963 27271
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2963

set_option maxHeartbeats 2000000 in
lemma cp3000 : 3000 ≤ Nat.primeCounting 27449 := by
  exact count_list [27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449] 27271 2985 27449
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp2985

set_option maxHeartbeats 2000000 in
lemma cp3004 : 3004 ≤ Nat.primeCounting 27487 := by
  exact count_list [27457, 27479, 27481, 27487] 27449 3000 27487
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3000

set_option maxHeartbeats 2000000 in
lemma cp3022 : 3022 ≤ Nat.primeCounting 27701 := by
  exact count_list [27509, 27527, 27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701] 27487 3004 27701
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3004

set_option maxHeartbeats 2000000 in
lemma cp3043 : 3043 ≤ Nat.primeCounting 27883 := by
  exact count_list [27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883] 27701 3022 27883
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3022

set_option maxHeartbeats 2000000 in
lemma cp3066 : 3066 ≤ Nat.primeCounting 28099 := by
  exact count_list [27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099] 27883 3043 28099
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3043

set_option maxHeartbeats 2000000 in
lemma cp3085 : 3085 ≤ Nat.primeCounting 28319 := by
  exact count_list [28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319] 28099 3066 28319
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3066

set_option maxHeartbeats 2000000 in
lemma cp3100 : 3100 ≤ Nat.primeCounting 28499 := by
  exact count_list [28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499] 28319 3085 28499
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3085

set_option maxHeartbeats 2000000 in
lemma cp3104 : 3104 ≤ Nat.primeCounting 28541 := by
  exact count_list [28513, 28517, 28537, 28541] 28499 3100 28541
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3100

set_option maxHeartbeats 2000000 in
lemma cp3130 : 3130 ≤ Nat.primeCounting 28729 := by
  exact count_list [28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663, 28669, 28687, 28697, 28703, 28711, 28723, 28729] 28541 3104 28729
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3104

set_option maxHeartbeats 2000000 in
lemma cp3153 : 3153 ≤ Nat.primeCounting 28979 := by
  exact count_list [28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979] 28729 3130 28979
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3130

set_option maxHeartbeats 2000000 in
lemma cp3179 : 3179 ≤ Nat.primeCounting 29243 := by
  exact count_list [29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243] 28979 3153 29243
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3153

set_option maxHeartbeats 2000000 in
lemma cp3200 : 3200 ≤ Nat.primeCounting 29443 := by
  exact count_list [29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443] 29243 3179 29443
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3179

set_option maxHeartbeats 2000000 in
lemma cp3204 : 3204 ≤ Nat.primeCounting 29501 := by
  exact count_list [29453, 29473, 29483, 29501] 29443 3200 29501
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3200

set_option maxHeartbeats 2000000 in
lemma cp3227 : 3227 ≤ Nat.primeCounting 29761 := by
  exact count_list [29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717, 29723, 29741, 29753, 29759, 29761] 29501 3204 29761
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3204

set_option maxHeartbeats 2000000 in
lemma cp3247 : 3247 ≤ Nat.primeCounting 30013 := by
  exact count_list [29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011, 30013] 29761 3227 30013
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3227

set_option maxHeartbeats 2000000 in
lemma cp3269 : 3269 ≤ Nat.primeCounting 30223 := by
  exact count_list [30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203, 30211, 30223] 30013 3247 30223
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3247

set_option maxHeartbeats 2000000 in
lemma cp3288 : 3288 ≤ Nat.primeCounting 30449 := by
  exact count_list [30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391, 30403, 30427, 30431, 30449] 30223 3269 30449
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3269

set_option maxHeartbeats 2000000 in
lemma cp3300 : 3300 ≤ Nat.primeCounting 30559 := by
  exact count_list [30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557, 30559] 30449 3288 30559
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3288

set_option maxHeartbeats 2000000 in
lemma cp3306 : 3306 ≤ Nat.primeCounting 30649 := by
  exact count_list [30577, 30593, 30631, 30637, 30643, 30649] 30559 3300 30649
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3300

set_option maxHeartbeats 2000000 in
lemma cp3325 : 3325 ≤ Nat.primeCounting 30841 := by
  exact count_list [30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841] 30649 3306 30841
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3306

set_option maxHeartbeats 2000000 in
lemma cp3344 : 3344 ≤ Nat.primeCounting 31039 := by
  exact count_list [30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039] 30841 3325 31039
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3325

set_option maxHeartbeats 2000000 in
lemma cp3366 : 3366 ≤ Nat.primeCounting 31237 := by
  exact count_list [31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219, 31223, 31231, 31237] 31039 3344 31237
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3344

set_option maxHeartbeats 2000000 in
lemma cp3386 : 3386 ≤ Nat.primeCounting 31469 := by
  exact count_list [31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393, 31397, 31469] 31237 3366 31469
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3366

set_option maxHeartbeats 2000000 in
lemma cp3400 : 3400 ≤ Nat.primeCounting 31601 := by
  exact count_list [31477, 31481, 31489, 31511, 31513, 31517, 31531, 31541, 31543, 31547, 31567, 31573, 31583, 31601] 31469 3386 31601
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3386

set_option maxHeartbeats 2000000 in
lemma cp3407 : 3407 ≤ Nat.primeCounting 31667 := by
  exact count_list [31607, 31627, 31643, 31649, 31657, 31663, 31667] 31601 3400 31667
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3400

set_option maxHeartbeats 2000000 in
lemma cp3426 : 3426 ≤ Nat.primeCounting 31891 := by
  exact count_list [31687, 31699, 31721, 31723, 31727, 31729, 31741, 31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859, 31873, 31883, 31891] 31667 3407 31891
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3407

set_option maxHeartbeats 2000000 in
lemma cp3445 : 3445 ≤ Nat.primeCounting 32099 := by
  exact count_list [31907, 31957, 31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089, 32099] 31891 3426 32099
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3426

set_option maxHeartbeats 2000000 in
lemma cp3464 : 3464 ≤ Nat.primeCounting 32303 := by
  exact count_list [32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297, 32299, 32303] 32099 3445 32303
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3445

set_option maxHeartbeats 2000000 in
lemma cp3488 : 3488 ≤ Nat.primeCounting 32503 := by
  exact count_list [32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503] 32303 3464 32503
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3464

set_option maxHeartbeats 2000000 in
lemma cp3500 : 3500 ≤ Nat.primeCounting 32609 := by
  exact count_list [32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609] 32503 3488 32609
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3488

set_option maxHeartbeats 2000000 in
lemma cp3512 : 3512 ≤ Nat.primeCounting 32749 := by
  exact count_list [32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749] 32609 3500 32749
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3500

set_option maxHeartbeats 2000000 in
lemma cp3538 : 3538 ≤ Nat.primeCounting 32999 := by
  exact count_list [32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957, 32969, 32971, 32983, 32987, 32993, 32999] 32749 3512 32999
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3512

set_option maxHeartbeats 2000000 in
lemma cp3562 : 3562 ≤ Nat.primeCounting 33247 := by
  exact count_list [33013, 33023, 33029, 33037, 33049, 33053, 33071, 33073, 33083, 33091, 33107, 33113, 33119, 33149, 33151, 33161, 33179, 33181, 33191, 33199, 33203, 33211, 33223, 33247] 32999 3538 33247
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3538

set_option maxHeartbeats 2000000 in
lemma cp3588 : 3588 ≤ Nat.primeCounting 33521 := by
  exact count_list [33287, 33289, 33301, 33311, 33317, 33329, 33331, 33343, 33347, 33349, 33353, 33359, 33377, 33391, 33403, 33409, 33413, 33427, 33457, 33461, 33469, 33479, 33487, 33493, 33503, 33521] 33247 3562 33521
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3562

set_option maxHeartbeats 2000000 in
lemma cp3600 : 3600 ≤ Nat.primeCounting 33613 := by
  exact count_list [33529, 33533, 33547, 33563, 33569, 33577, 33581, 33587, 33589, 33599, 33601, 33613] 33521 3588 33613
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3588

set_option maxHeartbeats 2000000 in
lemma cp3620 : 3620 ≤ Nat.primeCounting 33797 := by
  exact count_list [33617, 33619, 33623, 33629, 33637, 33641, 33647, 33679, 33703, 33713, 33721, 33739, 33749, 33751, 33757, 33767, 33769, 33773, 33791, 33797] 33613 3600 33797
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3600

set_option maxHeartbeats 2000000 in
lemma cp3647 : 3647 ≤ Nat.primeCounting 34129 := by
  exact count_list [33809, 33811, 33827, 33829, 33851, 33857, 33863, 33871, 33889, 33893, 33911, 33923, 33931, 33937, 33941, 33961, 33967, 33997, 34019, 34031, 34033, 34039, 34057, 34061, 34123, 34127, 34129] 33797 3620 34129
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3620

set_option maxHeartbeats 2000000 in
lemma cp3677 : 3677 ≤ Nat.primeCounting 34421 := by
  exact count_list [34141, 34147, 34157, 34159, 34171, 34183, 34211, 34213, 34217, 34231, 34253, 34259, 34261, 34267, 34273, 34283, 34297, 34301, 34303, 34313, 34319, 34327, 34337, 34351, 34361, 34367, 34369, 34381, 34403, 34421] 34129 3647 34421
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3647

set_option maxHeartbeats 2000000 in
lemma cp3700 : 3700 ≤ Nat.primeCounting 34649 := by
  exact count_list [34429, 34439, 34457, 34469, 34471, 34483, 34487, 34499, 34501, 34511, 34513, 34519, 34537, 34543, 34549, 34583, 34589, 34591, 34603, 34607, 34613, 34631, 34649] 34421 3677 34649
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3677

set_option maxHeartbeats 2000000 in
lemma cp3709 : 3709 ≤ Nat.primeCounting 34729 := by
  exact count_list [34651, 34667, 34673, 34679, 34687, 34693, 34703, 34721, 34729] 34649 3700 34729
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3700

set_option maxHeartbeats 2000000 in
lemma cp3738 : 3738 ≤ Nat.primeCounting 35069 := by
  exact count_list [34739, 34747, 34757, 34759, 34763, 34781, 34807, 34819, 34841, 34843, 34847, 34849, 34871, 34877, 34883, 34897, 34913, 34919, 34939, 34949, 34961, 34963, 34981, 35023, 35027, 35051, 35053, 35059, 35069] 34729 3709 35069
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3709

set_option maxHeartbeats 2000000 in
lemma cp3768 : 3768 ≤ Nat.primeCounting 35381 := by
  exact count_list [35081, 35083, 35089, 35099, 35107, 35111, 35117, 35129, 35141, 35149, 35153, 35159, 35171, 35201, 35221, 35227, 35251, 35257, 35267, 35279, 35281, 35291, 35311, 35317, 35323, 35327, 35339, 35353, 35363, 35381] 35069 3738 35381
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3738

set_option maxHeartbeats 2000000 in
lemma cp3795 : 3795 ≤ Nat.primeCounting 35677 := by
  exact count_list [35393, 35401, 35407, 35419, 35423, 35437, 35447, 35449, 35461, 35491, 35507, 35509, 35521, 35527, 35531, 35533, 35537, 35543, 35569, 35573, 35591, 35593, 35597, 35603, 35617, 35671, 35677] 35381 3768 35677
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3768

set_option maxHeartbeats 2000000 in
lemma cp3800 : 3800 ≤ Nat.primeCounting 35759 := by
  exact count_list [35729, 35731, 35747, 35753, 35759] 35677 3795 35759
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3795

set_option maxHeartbeats 2000000 in
lemma cp3822 : 3822 ≤ Nat.primeCounting 35983 := by
  exact count_list [35771, 35797, 35801, 35803, 35809, 35831, 35837, 35839, 35851, 35863, 35869, 35879, 35897, 35899, 35911, 35923, 35933, 35951, 35963, 35969, 35977, 35983] 35759 3800 35983
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3800

set_option maxHeartbeats 2000000 in
lemma cp3849 : 3849 ≤ Nat.primeCounting 36269 := by
  exact count_list [35993, 35999, 36007, 36011, 36013, 36017, 36037, 36061, 36067, 36073, 36083, 36097, 36107, 36109, 36131, 36137, 36151, 36161, 36187, 36191, 36209, 36217, 36229, 36241, 36251, 36263, 36269] 35983 3822 36269
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3822

set_option maxHeartbeats 2000000 in
lemma cp3876 : 3876 ≤ Nat.primeCounting 36559 := by
  exact count_list [36277, 36293, 36299, 36307, 36313, 36319, 36341, 36343, 36353, 36373, 36383, 36389, 36433, 36451, 36457, 36467, 36469, 36473, 36479, 36493, 36497, 36523, 36527, 36529, 36541, 36551, 36559] 36269 3849 36559
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3849

set_option maxHeartbeats 2000000 in
lemma cp3900 : 3900 ≤ Nat.primeCounting 36781 := by
  exact count_list [36563, 36571, 36583, 36587, 36599, 36607, 36629, 36637, 36643, 36653, 36671, 36677, 36683, 36691, 36697, 36709, 36713, 36721, 36739, 36749, 36761, 36767, 36779, 36781] 36559 3876 36781
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3876

set_option maxHeartbeats 2000000 in
lemma cp3907 : 3907 ≤ Nat.primeCounting 36847 := by
  exact count_list [36787, 36791, 36793, 36809, 36821, 36833, 36847] 36781 3900 36847
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3900

set_option maxHeartbeats 2000000 in
lemma cp3938 : 3938 ≤ Nat.primeCounting 37171 := by
  exact count_list [36857, 36871, 36877, 36887, 36899, 36901, 36913, 36919, 36923, 36929, 36931, 36943, 36947, 36973, 36979, 36997, 37003, 37013, 37019, 37021, 37039, 37049, 37057, 37061, 37087, 37097, 37117, 37123, 37139, 37159, 37171] 36847 3907 37171
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3907

set_option maxHeartbeats 2000000 in
lemma cp3969 : 3969 ≤ Nat.primeCounting 37501 := by
  exact count_list [37181, 37189, 37199, 37201, 37217, 37223, 37243, 37253, 37273, 37277, 37307, 37309, 37313, 37321, 37337, 37339, 37357, 37361, 37363, 37369, 37379, 37397, 37409, 37423, 37441, 37447, 37463, 37483, 37489, 37493, 37501] 37171 3938 37501
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3938

set_option maxHeartbeats 2000000 in
lemma cp4000 : 4000 ≤ Nat.primeCounting 37813 := by
  exact count_list [37507, 37511, 37517, 37529, 37537, 37547, 37549, 37561, 37567, 37571, 37573, 37579, 37589, 37591, 37607, 37619, 37633, 37643, 37649, 37657, 37663, 37691, 37693, 37699, 37717, 37747, 37781, 37783, 37799, 37811, 37813] 37501 3969 37813
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp3969

set_option maxHeartbeats 2000000 in
lemma cp4001 : 4001 ≤ Nat.primeCounting 37831 := by
  exact count_list [37831] 37813 4000 37831
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4000

set_option maxHeartbeats 2000000 in
lemma cp4028 : 4028 ≤ Nat.primeCounting 38167 := by
  exact count_list [37847, 37853, 37861, 37871, 37879, 37889, 37897, 37907, 37951, 37957, 37963, 37967, 37987, 37991, 37993, 37997, 38011, 38039, 38047, 38053, 38069, 38083, 38113, 38119, 38149, 38153, 38167] 37831 4001 38167
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4001

set_option maxHeartbeats 2000000 in
lemma cp4058 : 4058 ≤ Nat.primeCounting 38461 := by
  exact count_list [38177, 38183, 38189, 38197, 38201, 38219, 38231, 38237, 38239, 38261, 38273, 38281, 38287, 38299, 38303, 38317, 38321, 38327, 38329, 38333, 38351, 38371, 38377, 38393, 38431, 38447, 38449, 38453, 38459, 38461] 38167 4028 38461
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4028

set_option maxHeartbeats 2000000 in
lemma cp4087 : 4087 ≤ Nat.primeCounting 38783 := by
  exact count_list [38501, 38543, 38557, 38561, 38567, 38569, 38593, 38603, 38609, 38611, 38629, 38639, 38651, 38653, 38669, 38671, 38677, 38693, 38699, 38707, 38711, 38713, 38723, 38729, 38737, 38747, 38749, 38767, 38783] 38461 4058 38783
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4058

set_option maxHeartbeats 2000000 in
lemma cp4100 : 4100 ≤ Nat.primeCounting 38921 := by
  exact count_list [38791, 38803, 38821, 38833, 38839, 38851, 38861, 38867, 38873, 38891, 38903, 38917, 38921] 38783 4087 38921
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4087

set_option maxHeartbeats 2000000 in
lemma cp4114 : 4114 ≤ Nat.primeCounting 39089 := by
  exact count_list [38923, 38933, 38953, 38959, 38971, 38977, 38993, 39019, 39023, 39041, 39043, 39047, 39079, 39089] 38921 4100 39089
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4100

set_option maxHeartbeats 2000000 in
lemma cp4147 : 4147 ≤ Nat.primeCounting 39383 := by
  exact count_list [39097, 39103, 39107, 39113, 39119, 39133, 39139, 39157, 39161, 39163, 39181, 39191, 39199, 39209, 39217, 39227, 39229, 39233, 39239, 39241, 39251, 39293, 39301, 39313, 39317, 39323, 39341, 39343, 39359, 39367, 39371, 39373, 39383] 39089 4114 39383
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4114

set_option maxHeartbeats 2000000 in
lemma cp4177 : 4177 ≤ Nat.primeCounting 39733 := by
  exact count_list [39397, 39409, 39419, 39439, 39443, 39451, 39461, 39499, 39503, 39509, 39511, 39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619, 39623, 39631, 39659, 39667, 39671, 39679, 39703, 39709, 39719, 39727, 39733] 39383 4147 39733
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4147

set_option maxHeartbeats 2000000 in
lemma cp4200 : 4200 ≤ Nat.primeCounting 39971 := by
  exact count_list [39749, 39761, 39769, 39779, 39791, 39799, 39821, 39827, 39829, 39839, 39841, 39847, 39857, 39863, 39869, 39877, 39883, 39887, 39901, 39929, 39937, 39953, 39971] 39733 4177 39971
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4177

set_option maxHeartbeats 2000000 in
lemma cp4208 : 4208 ≤ Nat.primeCounting 40039 := by
  exact count_list [39979, 39983, 39989, 40009, 40013, 40031, 40037, 40039] 39971 4200 40039
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4200

set_option maxHeartbeats 2000000 in
lemma cp4236 : 4236 ≤ Nat.primeCounting 40387 := by
  exact count_list [40063, 40087, 40093, 40099, 40111, 40123, 40127, 40129, 40151, 40153, 40163, 40169, 40177, 40189, 40193, 40213, 40231, 40237, 40241, 40253, 40277, 40283, 40289, 40343, 40351, 40357, 40361, 40387] 40039 4208 40387
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4208

set_option maxHeartbeats 2000000 in
lemma cp4261 : 4261 ≤ Nat.primeCounting 40693 := by
  exact count_list [40423, 40427, 40429, 40433, 40459, 40471, 40483, 40487, 40493, 40499, 40507, 40519, 40529, 40531, 40543, 40559, 40577, 40583, 40591, 40597, 40609, 40627, 40637, 40639, 40693] 40387 4236 40693
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4236

set_option maxHeartbeats 2000000 in
lemma cp4289 : 4289 ≤ Nat.primeCounting 40961 := by
  exact count_list [40697, 40699, 40709, 40739, 40751, 40759, 40763, 40771, 40787, 40801, 40813, 40819, 40823, 40829, 40841, 40847, 40849, 40853, 40867, 40879, 40883, 40897, 40903, 40927, 40933, 40939, 40949, 40961] 40693 4261 40961
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4261

set_option maxHeartbeats 2000000 in
lemma cp4300 : 4300 ≤ Nat.primeCounting 41081 := by
  exact count_list [40973, 40993, 41011, 41017, 41023, 41039, 41047, 41051, 41057, 41077, 41081] 40961 4289 41081
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4289

set_option maxHeartbeats 2000000 in
lemma cp4321 : 4321 ≤ Nat.primeCounting 41263 := by
  exact count_list [41113, 41117, 41131, 41141, 41143, 41149, 41161, 41177, 41179, 41183, 41189, 41201, 41203, 41213, 41221, 41227, 41231, 41233, 41243, 41257, 41263] 41081 4300 41263
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4300

set_option maxHeartbeats 2000000 in
lemma cp4349 : 4349 ≤ Nat.primeCounting 41597 := by
  exact count_list [41269, 41281, 41299, 41333, 41341, 41351, 41357, 41381, 41387, 41389, 41399, 41411, 41413, 41443, 41453, 41467, 41479, 41491, 41507, 41513, 41519, 41521, 41539, 41543, 41549, 41579, 41593, 41597] 41263 4321 41597
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4321

set_option maxHeartbeats 2000000 in
lemma cp4381 : 4381 ≤ Nat.primeCounting 41903 := by
  exact count_list [41603, 41609, 41611, 41617, 41621, 41627, 41641, 41647, 41651, 41659, 41669, 41681, 41687, 41719, 41729, 41737, 41759, 41761, 41771, 41777, 41801, 41809, 41813, 41843, 41849, 41851, 41863, 41879, 41887, 41893, 41897, 41903] 41597 4349 41903
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4349

set_option maxHeartbeats 2000000 in
lemma cp4400 : 4400 ≤ Nat.primeCounting 42073 := by
  exact count_list [41911, 41927, 41941, 41947, 41953, 41957, 41959, 41969, 41981, 41983, 41999, 42013, 42017, 42019, 42023, 42043, 42061, 42071, 42073] 41903 4381 42073
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4381

set_option maxHeartbeats 2000000 in
lemma cp4417 : 4417 ≤ Nat.primeCounting 42239 := by
  exact count_list [42083, 42089, 42101, 42131, 42139, 42157, 42169, 42179, 42181, 42187, 42193, 42197, 42209, 42221, 42223, 42227, 42239] 42073 4400 42239
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4400

set_option maxHeartbeats 2000000 in
lemma cp4455 : 4455 ≤ Nat.primeCounting 42611 := by
  exact count_list [42257, 42281, 42283, 42293, 42299, 42307, 42323, 42331, 42337, 42349, 42359, 42373, 42379, 42391, 42397, 42403, 42407, 42409, 42433, 42437, 42443, 42451, 42457, 42461, 42463, 42467, 42473, 42487, 42491, 42499, 42509, 42533, 42557, 42569, 42571, 42577, 42589, 42611] 42239 4417 42611
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4417

set_option maxHeartbeats 2000000 in
lemma cp4498 : 4498 ≤ Nat.primeCounting 43037 := by
  exact count_list [42641, 42643, 42649, 42667, 42677, 42683, 42689, 42697, 42701, 42703, 42709, 42719, 42727, 42737, 42743, 42751, 42767, 42773, 42787, 42793, 42797, 42821, 42829, 42839, 42841, 42853, 42859, 42863, 42899, 42901, 42923, 42929, 42937, 42943, 42953, 42961, 42967, 42979, 42989, 43003, 43013, 43019, 43037] 42611 4455 43037
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4455

set_option maxHeartbeats 2000000 in
lemma cp4500 : 4500 ≤ Nat.primeCounting 43051 := by
  exact count_list [43049, 43051] 43037 4498 43051
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4498

set_option maxHeartbeats 2000000 in
lemma cp4533 : 4533 ≤ Nat.primeCounting 43487 := by
  exact count_list [43063, 43067, 43093, 43103, 43117, 43133, 43151, 43159, 43177, 43189, 43201, 43207, 43223, 43237, 43261, 43271, 43283, 43291, 43313, 43319, 43321, 43331, 43391, 43397, 43399, 43403, 43411, 43427, 43441, 43451, 43457, 43481, 43487] 43051 4500 43487
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4500

set_option maxHeartbeats 2000000 in
lemma cp4566 : 4566 ≤ Nat.primeCounting 43867 := by
  exact count_list [43499, 43517, 43541, 43543, 43573, 43577, 43579, 43591, 43597, 43607, 43609, 43613, 43627, 43633, 43649, 43651, 43661, 43669, 43691, 43711, 43717, 43721, 43753, 43759, 43777, 43781, 43783, 43787, 43789, 43793, 43801, 43853, 43867] 43487 4533 43867
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4533

set_option maxHeartbeats 2000000 in
lemma cp4600 : 4600 ≤ Nat.primeCounting 44201 := by
  exact count_list [43889, 43891, 43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 44017, 44021, 44027, 44029, 44041, 44053, 44059, 44071, 44087, 44089, 44101, 44111, 44119, 44123, 44129, 44131, 44159, 44171, 44179, 44189, 44201] 43867 4566 44201
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4566

set_option maxHeartbeats 2000000 in
lemma cp4603 : 4603 ≤ Nat.primeCounting 44221 := by
  exact count_list [44203, 44207, 44221] 44201 4600 44221
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4600

set_option maxHeartbeats 2000000 in
lemma cp4639 : 4639 ≤ Nat.primeCounting 44633 := by
  exact count_list [44249, 44257, 44263, 44267, 44269, 44273, 44279, 44281, 44293, 44351, 44357, 44371, 44381, 44383, 44389, 44417, 44449, 44453, 44483, 44491, 44497, 44501, 44507, 44519, 44531, 44533, 44537, 44543, 44549, 44563, 44579, 44587, 44617, 44621, 44623, 44633] 44221 4603 44633
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4603

set_option maxHeartbeats 2000000 in
lemma cp4677 : 4677 ≤ Nat.primeCounting 45013 := by
  exact count_list [44641, 44647, 44651, 44657, 44683, 44687, 44699, 44701, 44711, 44729, 44741, 44753, 44771, 44773, 44777, 44789, 44797, 44809, 44819, 44839, 44843, 44851, 44867, 44879, 44887, 44893, 44909, 44917, 44927, 44939, 44953, 44959, 44963, 44971, 44983, 44987, 45007, 45013] 44633 4639 45013
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4639

set_option maxHeartbeats 2000000 in
lemma cp4700 : 4700 ≤ Nat.primeCounting 45307 := by
  exact count_list [45053, 45061, 45077, 45083, 45119, 45121, 45127, 45131, 45137, 45139, 45161, 45179, 45181, 45191, 45197, 45233, 45247, 45259, 45263, 45281, 45289, 45293, 45307] 45013 4677 45307
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4677

set_option maxHeartbeats 2000000 in
lemma cp4713 : 4713 ≤ Nat.primeCounting 45433 := by
  exact count_list [45317, 45319, 45329, 45337, 45341, 45343, 45361, 45377, 45389, 45403, 45413, 45427, 45433] 45307 4700 45433
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4700

set_option maxHeartbeats 2000000 in
lemma cp4747 : 4747 ≤ Nat.primeCounting 45827 := by
  exact count_list [45439, 45481, 45491, 45497, 45503, 45523, 45533, 45541, 45553, 45557, 45569, 45587, 45589, 45599, 45613, 45631, 45641, 45659, 45667, 45673, 45677, 45691, 45697, 45707, 45737, 45751, 45757, 45763, 45767, 45779, 45817, 45821, 45823, 45827] 45433 4713 45827
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4713

set_option maxHeartbeats 2000000 in
lemma cp4780 : 4780 ≤ Nat.primeCounting 46199 := by
  exact count_list [45833, 45841, 45853, 45863, 45869, 45887, 45893, 45943, 45949, 45953, 45959, 45971, 45979, 45989, 46021, 46027, 46049, 46051, 46061, 46073, 46091, 46093, 46099, 46103, 46133, 46141, 46147, 46153, 46171, 46181, 46183, 46187, 46199] 45827 4747 46199
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4747

set_option maxHeartbeats 2000000 in
lemma cp4800 : 4800 ≤ Nat.primeCounting 46447 := by
  exact count_list [46219, 46229, 46237, 46261, 46271, 46273, 46279, 46301, 46307, 46309, 46327, 46337, 46349, 46351, 46381, 46399, 46411, 46439, 46441, 46447] 46199 4780 46447
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4780

set_option maxHeartbeats 2000000 in
lemma cp4811 : 4811 ≤ Nat.primeCounting 46559 := by
  exact count_list [46451, 46457, 46471, 46477, 46489, 46499, 46507, 46511, 46523, 46549, 46559] 46447 4800 46559
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4800

set_option maxHeartbeats 2000000 in
lemma cp4846 : 4846 ≤ Nat.primeCounting 46901 := by
  exact count_list [46567, 46573, 46589, 46591, 46601, 46619, 46633, 46639, 46643, 46649, 46663, 46679, 46681, 46687, 46691, 46703, 46723, 46727, 46747, 46751, 46757, 46769, 46771, 46807, 46811, 46817, 46819, 46829, 46831, 46853, 46861, 46867, 46877, 46889, 46901] 46559 4811 46901
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4811

set_option maxHeartbeats 2000000 in
lemma cp4873 : 4873 ≤ Nat.primeCounting 47269 := by
  exact count_list [46919, 46933, 46957, 46993, 46997, 47017, 47041, 47051, 47057, 47059, 47087, 47093, 47111, 47119, 47123, 47129, 47137, 47143, 47147, 47149, 47161, 47189, 47207, 47221, 47237, 47251, 47269] 46901 4846 47269
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4846

set_option maxHeartbeats 2000000 in
lemma cp4900 : 4900 ≤ Nat.primeCounting 47527 := by
  exact count_list [47279, 47287, 47293, 47297, 47303, 47309, 47317, 47339, 47351, 47353, 47363, 47381, 47387, 47389, 47407, 47417, 47419, 47431, 47441, 47459, 47491, 47497, 47501, 47507, 47513, 47521, 47527] 47269 4873 47527
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4873

set_option maxHeartbeats 2000000 in
lemma cp4904 : 4904 ≤ Nat.primeCounting 47569 := by
  exact count_list [47533, 47543, 47563, 47569] 47527 4900 47569
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4900

set_option maxHeartbeats 2000000 in
lemma cp4937 : 4937 ≤ Nat.primeCounting 47911 := by
  exact count_list [47581, 47591, 47599, 47609, 47623, 47629, 47639, 47653, 47657, 47659, 47681, 47699, 47701, 47711, 47713, 47717, 47737, 47741, 47743, 47777, 47779, 47791, 47797, 47807, 47809, 47819, 47837, 47843, 47857, 47869, 47881, 47903, 47911] 47569 4904 47911
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4904

set_option maxHeartbeats 2000000 in
lemma cp4967 : 4967 ≤ Nat.primeCounting 48259 := by
  exact count_list [47917, 47933, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 48017, 48023, 48029, 48049, 48073, 48079, 48091, 48109, 48119, 48121, 48131, 48157, 48163, 48179, 48187, 48193, 48197, 48221, 48239, 48247, 48259] 47911 4937 48259
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4937

set_option maxHeartbeats 2000000 in
lemma cp4999 : 4999 ≤ Nat.primeCounting 48593 := by
  exact count_list [48271, 48281, 48299, 48311, 48313, 48337, 48341, 48353, 48371, 48383, 48397, 48407, 48409, 48413, 48437, 48449, 48463, 48473, 48479, 48481, 48487, 48491, 48497, 48523, 48527, 48533, 48539, 48541, 48563, 48571, 48589, 48593] 48259 4967 48593
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4967

set_option maxHeartbeats 2000000 in
lemma cp5000 : 5000 ≤ Nat.primeCounting 48611 := by
  exact count_list [48611] 48593 4999 48611
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp4999

set_option maxHeartbeats 2000000 in
lemma cp5031 : 5031 ≤ Nat.primeCounting 48947 := by
  exact count_list [48619, 48623, 48647, 48649, 48661, 48673, 48677, 48679, 48731, 48733, 48751, 48757, 48761, 48767, 48779, 48781, 48787, 48799, 48809, 48817, 48821, 48823, 48847, 48857, 48859, 48869, 48871, 48883, 48889, 48907, 48947] 48611 5000 48947
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5000

set_option maxHeartbeats 2000000 in
lemma cp5066 : 5066 ≤ Nat.primeCounting 49297 := by
  exact count_list [48953, 48973, 48989, 48991, 49003, 49009, 49019, 49031, 49033, 49037, 49043, 49057, 49069, 49081, 49103, 49109, 49117, 49121, 49123, 49139, 49157, 49169, 49171, 49177, 49193, 49199, 49201, 49207, 49211, 49223, 49253, 49261, 49277, 49279, 49297] 48947 5031 49297
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5031

set_option maxHeartbeats 2000000 in
lemma cp5100 : 5100 ≤ Nat.primeCounting 49663 := by
  exact count_list [49307, 49331, 49333, 49339, 49363, 49367, 49369, 49391, 49393, 49409, 49411, 49417, 49429, 49433, 49451, 49459, 49463, 49477, 49481, 49499, 49523, 49529, 49531, 49537, 49547, 49549, 49559, 49597, 49603, 49613, 49627, 49633, 49639, 49663] 49297 5066 49663
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5066

set_option maxHeartbeats 2000000 in
lemma cp5102 : 5102 ≤ Nat.primeCounting 49669 := by
  exact count_list [49667, 49669] 49663 5100 49669
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5100

set_option maxHeartbeats 2000000 in
lemma cp5139 : 5139 ≤ Nat.primeCounting 50053 := by
  exact count_list [49681, 49697, 49711, 49727, 49739, 49741, 49747, 49757, 49783, 49787, 49789, 49801, 49807, 49811, 49823, 49831, 49843, 49853, 49871, 49877, 49891, 49919, 49921, 49927, 49937, 49939, 49943, 49957, 49991, 49993, 49999, 50021, 50023, 50033, 50047, 50051, 50053] 49669 5102 50053
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5102

set_option maxHeartbeats 2000000 in
lemma cp5178 : 5178 ≤ Nat.primeCounting 50461 := by
  exact count_list [50069, 50077, 50087, 50093, 50101, 50111, 50119, 50123, 50129, 50131, 50147, 50153, 50159, 50177, 50207, 50221, 50227, 50231, 50261, 50263, 50273, 50287, 50291, 50311, 50321, 50329, 50333, 50341, 50359, 50363, 50377, 50383, 50387, 50411, 50417, 50423, 50441, 50459, 50461] 50053 5139 50461
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5139

set_option maxHeartbeats 2000000 in
lemma cp5200 : 5200 ≤ Nat.primeCounting 50753 := by
  exact count_list [50497, 50503, 50513, 50527, 50539, 50543, 50549, 50551, 50581, 50587, 50591, 50593, 50599, 50627, 50647, 50651, 50671, 50683, 50707, 50723, 50741, 50753] 50461 5178 50753
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5178

set_option maxHeartbeats 2000000 in
lemma cp5213 : 5213 ≤ Nat.primeCounting 50893 := by
  exact count_list [50767, 50773, 50777, 50789, 50821, 50833, 50839, 50849, 50857, 50867, 50873, 50891, 50893] 50753 5200 50893
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5200

set_option maxHeartbeats 2000000 in
lemma cp5247 : 5247 ≤ Nat.primeCounting 51283 := by
  exact count_list [50909, 50923, 50929, 50951, 50957, 50969, 50971, 50989, 50993, 51001, 51031, 51043, 51047, 51059, 51061, 51071, 51109, 51131, 51133, 51137, 51151, 51157, 51169, 51193, 51197, 51199, 51203, 51217, 51229, 51239, 51241, 51257, 51263, 51283] 50893 5213 51283
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5213

set_option maxHeartbeats 2000000 in
lemma cp5286 : 5286 ≤ Nat.primeCounting 51647 := by
  exact count_list [51287, 51307, 51329, 51341, 51343, 51347, 51349, 51361, 51383, 51407, 51413, 51419, 51421, 51427, 51431, 51437, 51439, 51449, 51461, 51473, 51479, 51481, 51487, 51503, 51511, 51517, 51521, 51539, 51551, 51563, 51577, 51581, 51593, 51599, 51607, 51613, 51631, 51637, 51647] 51283 5247 51647
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5247

set_option maxHeartbeats 2000000 in
lemma cp5300 : 5300 ≤ Nat.primeCounting 51803 := by
  exact count_list [51659, 51673, 51679, 51683, 51691, 51713, 51719, 51721, 51749, 51767, 51769, 51787, 51797, 51803] 51647 5286 51803
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5286

set_option maxHeartbeats 2000000 in
lemma cp5326 : 5326 ≤ Nat.primeCounting 52069 := by
  exact count_list [51817, 51827, 51829, 51839, 51853, 51859, 51869, 51871, 51893, 51899, 51907, 51913, 51929, 51941, 51949, 51971, 51973, 51977, 51991, 52009, 52021, 52027, 52051, 52057, 52067, 52069] 51803 5300 52069
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5300

set_option maxHeartbeats 2000000 in
lemma cp5362 : 5362 ≤ Nat.primeCounting 52517 := by
  exact count_list [52081, 52103, 52121, 52127, 52147, 52153, 52163, 52177, 52181, 52183, 52189, 52201, 52223, 52237, 52249, 52253, 52259, 52267, 52289, 52291, 52301, 52313, 52321, 52361, 52363, 52369, 52379, 52387, 52391, 52433, 52453, 52457, 52489, 52501, 52511, 52517] 52069 5326 52517
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5326

set_option maxHeartbeats 2000000 in
lemma cp5399 : 5399 ≤ Nat.primeCounting 52903 := by
  exact count_list [52529, 52541, 52543, 52553, 52561, 52567, 52571, 52579, 52583, 52609, 52627, 52631, 52639, 52667, 52673, 52691, 52697, 52709, 52711, 52721, 52727, 52733, 52747, 52757, 52769, 52783, 52807, 52813, 52817, 52837, 52859, 52861, 52879, 52883, 52889, 52901, 52903] 52517 5362 52903
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5362

set_option maxHeartbeats 2000000 in
lemma cp5400 : 5400 ≤ Nat.primeCounting 52919 := by
  exact count_list [52919] 52903 5399 52919
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5399

set_option maxHeartbeats 2000000 in
lemma cp5439 : 5439 ≤ Nat.primeCounting 53323 := by
  exact count_list [52937, 52951, 52957, 52963, 52967, 52973, 52981, 52999, 53003, 53017, 53047, 53051, 53069, 53077, 53087, 53089, 53093, 53101, 53113, 53117, 53129, 53147, 53149, 53161, 53171, 53173, 53189, 53197, 53201, 53231, 53233, 53239, 53267, 53269, 53279, 53281, 53299, 53309, 53323] 52919 5400 53323
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5400

set_option maxHeartbeats 2000000 in
lemma cp5477 : 5477 ≤ Nat.primeCounting 53759 := by
  exact count_list [53327, 53353, 53359, 53377, 53381, 53401, 53407, 53411, 53419, 53437, 53441, 53453, 53479, 53503, 53507, 53527, 53549, 53551, 53569, 53591, 53593, 53597, 53609, 53611, 53617, 53623, 53629, 53633, 53639, 53653, 53657, 53681, 53693, 53699, 53717, 53719, 53731, 53759] 53323 5439 53759
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5439

set_option maxHeartbeats 2000000 in
lemma cp5500 : 5500 ≤ Nat.primeCounting 53993 := by
  exact count_list [53773, 53777, 53783, 53791, 53813, 53819, 53831, 53849, 53857, 53861, 53881, 53887, 53891, 53897, 53899, 53917, 53923, 53927, 53939, 53951, 53959, 53987, 53993] 53759 5477 53993
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5477

set_option maxHeartbeats 2000000 in
lemma cp5516 : 5516 ≤ Nat.primeCounting 54181 := by
  exact count_list [54001, 54011, 54013, 54037, 54049, 54059, 54083, 54091, 54101, 54121, 54133, 54139, 54151, 54163, 54167, 54181] 53993 5500 54181
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5500

set_option maxHeartbeats 2000000 in
lemma cp5557 : 5557 ≤ Nat.primeCounting 54601 := by
  exact count_list [54193, 54217, 54251, 54269, 54277, 54287, 54293, 54311, 54319, 54323, 54331, 54347, 54361, 54367, 54371, 54377, 54401, 54403, 54409, 54413, 54419, 54421, 54437, 54443, 54449, 54469, 54493, 54497, 54499, 54503, 54517, 54521, 54539, 54541, 54547, 54559, 54563, 54577, 54581, 54583, 54601] 54181 5516 54601
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5516

set_option maxHeartbeats 2000000 in
lemma cp5596 : 5596 ≤ Nat.primeCounting 55057 := by
  exact count_list [54617, 54623, 54629, 54631, 54647, 54667, 54673, 54679, 54709, 54713, 54721, 54727, 54751, 54767, 54773, 54779, 54787, 54799, 54829, 54833, 54851, 54869, 54877, 54881, 54907, 54917, 54919, 54941, 54949, 54959, 54973, 54979, 54983, 55001, 55009, 55021, 55049, 55051, 55057] 54601 5557 55057
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5557

set_option maxHeartbeats 2000000 in
lemma cp5600 : 5600 ≤ Nat.primeCounting 55103 := by
  exact count_list [55061, 55073, 55079, 55103] 55057 5596 55103
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5596

set_option maxHeartbeats 2000000 in
lemma cp5632 : 5632 ≤ Nat.primeCounting 55487 := by
  exact count_list [55109, 55117, 55127, 55147, 55163, 55171, 55201, 55207, 55213, 55217, 55219, 55229, 55243, 55249, 55259, 55291, 55313, 55331, 55333, 55337, 55339, 55343, 55351, 55373, 55381, 55399, 55411, 55439, 55441, 55457, 55469, 55487] 55103 5600 55487
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5600

set_option maxHeartbeats 2000000 in
lemma cp5672 : 5672 ≤ Nat.primeCounting 55889 := by
  exact count_list [55501, 55511, 55529, 55541, 55547, 55579, 55589, 55603, 55609, 55619, 55621, 55631, 55633, 55639, 55661, 55663, 55667, 55673, 55681, 55691, 55697, 55711, 55717, 55721, 55733, 55763, 55787, 55793, 55799, 55807, 55813, 55817, 55819, 55823, 55829, 55837, 55843, 55849, 55871, 55889] 55487 5632 55889
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5632

set_option maxHeartbeats 2000000 in
lemma cp5700 : 5700 ≤ Nat.primeCounting 56179 := by
  exact count_list [55897, 55901, 55903, 55921, 55927, 55931, 55933, 55949, 55967, 55987, 55997, 56003, 56009, 56039, 56041, 56053, 56081, 56087, 56093, 56099, 56101, 56113, 56123, 56131, 56149, 56167, 56171, 56179] 55889 5672 56179
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5672

set_option maxHeartbeats 2000000 in
lemma cp5711 : 5711 ≤ Nat.primeCounting 56311 := by
  exact count_list [56197, 56207, 56209, 56237, 56239, 56249, 56263, 56267, 56269, 56299, 56311] 56179 5700 56311
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5700

set_option maxHeartbeats 2000000 in
lemma cp5754 : 5754 ≤ Nat.primeCounting 56747 := by
  exact count_list [56333, 56359, 56369, 56377, 56383, 56393, 56401, 56417, 56431, 56437, 56443, 56453, 56467, 56473, 56477, 56479, 56489, 56501, 56503, 56509, 56519, 56527, 56531, 56533, 56543, 56569, 56591, 56597, 56599, 56611, 56629, 56633, 56659, 56663, 56671, 56681, 56687, 56701, 56711, 56713, 56731, 56737, 56747] 56311 5711 56747
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5711

set_option maxHeartbeats 2000000 in
lemma cp5800 : 5800 ≤ Nat.primeCounting 57191 := by
  exact count_list [56767, 56773, 56779, 56783, 56807, 56809, 56813, 56821, 56827, 56843, 56857, 56873, 56891, 56893, 56897, 56909, 56911, 56921, 56923, 56929, 56941, 56951, 56957, 56963, 56983, 56989, 56993, 56999, 57037, 57041, 57047, 57059, 57073, 57077, 57089, 57097, 57107, 57119, 57131, 57139, 57143, 57149, 57163, 57173, 57179, 57191] 56747 5754 57191
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5754

set_option maxHeartbeats 2000000 in
lemma cp5804 : 5804 ≤ Nat.primeCounting 57223 := by
  exact count_list [57193, 57203, 57221, 57223] 57191 5800 57223
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5800

set_option maxHeartbeats 2000000 in
lemma cp5852 : 5852 ≤ Nat.primeCounting 57773 := by
  exact count_list [57241, 57251, 57259, 57269, 57271, 57283, 57287, 57301, 57329, 57331, 57347, 57349, 57367, 57373, 57383, 57389, 57397, 57413, 57427, 57457, 57467, 57487, 57493, 57503, 57527, 57529, 57557, 57559, 57571, 57587, 57593, 57601, 57637, 57641, 57649, 57653, 57667, 57679, 57689, 57697, 57709, 57713, 57719, 57727, 57731, 57737, 57751, 57773] 57223 5804 57773
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5804

set_option maxHeartbeats 2000000 in
lemma cp5900 : 5900 ≤ Nat.primeCounting 58237 := by
  exact count_list [57781, 57787, 57791, 57793, 57803, 57809, 57829, 57839, 57847, 57853, 57859, 57881, 57899, 57901, 57917, 57923, 57943, 57947, 57973, 57977, 57991, 58013, 58027, 58031, 58043, 58049, 58057, 58061, 58067, 58073, 58099, 58109, 58111, 58129, 58147, 58151, 58153, 58169, 58171, 58189, 58193, 58199, 58207, 58211, 58217, 58229, 58231, 58237] 57773 5852 58237
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5852

set_option maxHeartbeats 2000000 in
lemma cp5903 : 5903 ≤ Nat.primeCounting 58309 := by
  exact count_list [58243, 58271, 58309] 58237 5900 58309
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5900

set_option maxHeartbeats 2000000 in
lemma cp5949 : 5949 ≤ Nat.primeCounting 58831 := by
  exact count_list [58313, 58321, 58337, 58363, 58367, 58369, 58379, 58391, 58393, 58403, 58411, 58417, 58427, 58439, 58441, 58451, 58453, 58477, 58481, 58511, 58537, 58543, 58549, 58567, 58573, 58579, 58601, 58603, 58613, 58631, 58657, 58661, 58679, 58687, 58693, 58699, 58711, 58727, 58733, 58741, 58757, 58763, 58771, 58787, 58789, 58831] 58309 5903 58831
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5903

set_option maxHeartbeats 2000000 in
lemma cp6000 : 6000 ≤ Nat.primeCounting 59359 := by
  exact count_list [58889, 58897, 58901, 58907, 58909, 58913, 58921, 58937, 58943, 58963, 58967, 58979, 58991, 58997, 59009, 59011, 59021, 59023, 59029, 59051, 59053, 59063, 59069, 59077, 59083, 59093, 59107, 59113, 59119, 59123, 59141, 59149, 59159, 59167, 59183, 59197, 59207, 59209, 59219, 59221, 59233, 59239, 59243, 59263, 59273, 59281, 59333, 59341, 59351, 59357, 59359] 58831 5949 59359
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp5949

set_option maxHeartbeats 2000000 in
lemma cp6003 : 6003 ≤ Nat.primeCounting 59387 := by
  exact count_list [59369, 59377, 59387] 59359 6000 59387
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6000

set_option maxHeartbeats 2000000 in
lemma cp6056 : 6056 ≤ Nat.primeCounting 59981 := by
  exact count_list [59393, 59399, 59407, 59417, 59419, 59441, 59443, 59447, 59453, 59467, 59471, 59473, 59497, 59509, 59513, 59539, 59557, 59561, 59567, 59581, 59611, 59617, 59621, 59627, 59629, 59651, 59659, 59663, 59669, 59671, 59693, 59699, 59707, 59723, 59729, 59743, 59747, 59753, 59771, 59779, 59791, 59797, 59809, 59833, 59863, 59879, 59887, 59921, 59929, 59951, 59957, 59971, 59981] 59387 6003 59981
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6003

set_option maxHeartbeats 2000000 in
lemma cp6100 : 6100 ≤ Nat.primeCounting 60497 := by
  exact count_list [59999, 60013, 60017, 60029, 60037, 60041, 60077, 60083, 60089, 60091, 60101, 60103, 60107, 60127, 60133, 60139, 60149, 60161, 60167, 60169, 60209, 60217, 60223, 60251, 60257, 60259, 60271, 60289, 60293, 60317, 60331, 60337, 60343, 60353, 60373, 60383, 60397, 60413, 60427, 60443, 60449, 60457, 60493, 60497] 59981 6056 60497
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6056

set_option maxHeartbeats 2000000 in
lemma cp6104 : 6104 ≤ Nat.primeCounting 60539 := by
  exact count_list [60509, 60521, 60527, 60539] 60497 6100 60539
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6100

set_option maxHeartbeats 2000000 in
lemma cp6154 : 6154 ≤ Nat.primeCounting 61099 := by
  exact count_list [60589, 60601, 60607, 60611, 60617, 60623, 60631, 60637, 60647, 60649, 60659, 60661, 60679, 60689, 60703, 60719, 60727, 60733, 60737, 60757, 60761, 60763, 60773, 60779, 60793, 60811, 60821, 60859, 60869, 60887, 60889, 60899, 60901, 60913, 60917, 60919, 60923, 60937, 60943, 60953, 60961, 61001, 61007, 61027, 61031, 61043, 61051, 61057, 61091, 61099] 60539 6104 61099
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6104

set_option maxHeartbeats 2000000 in
lemma cp6200 : 6200 ≤ Nat.primeCounting 61631 := by
  exact count_list [61121, 61129, 61141, 61151, 61153, 61169, 61211, 61223, 61231, 61253, 61261, 61283, 61291, 61297, 61331, 61333, 61339, 61343, 61357, 61363, 61379, 61381, 61403, 61409, 61417, 61441, 61463, 61469, 61471, 61483, 61487, 61493, 61507, 61511, 61519, 61543, 61547, 61553, 61559, 61561, 61583, 61603, 61609, 61613, 61627, 61631] 61099 6154 61631
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6154

set_option maxHeartbeats 2000000 in
lemma cp6204 : 6204 ≤ Nat.primeCounting 61657 := by
  exact count_list [61637, 61643, 61651, 61657] 61631 6200 61657
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6200

set_option maxHeartbeats 2000000 in
lemma cp6255 : 6255 ≤ Nat.primeCounting 62219 := by
  exact count_list [61667, 61673, 61681, 61687, 61703, 61717, 61723, 61729, 61751, 61757, 61781, 61813, 61819, 61837, 61843, 61861, 61871, 61879, 61909, 61927, 61933, 61949, 61961, 61967, 61979, 61981, 61987, 61991, 62003, 62011, 62017, 62039, 62047, 62053, 62057, 62071, 62081, 62099, 62119, 62129, 62131, 62137, 62141, 62143, 62171, 62189, 62191, 62201, 62207, 62213, 62219] 61657 6204 62219
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6204

set_option maxHeartbeats 2000000 in
lemma cp6300 : 6300 ≤ Nat.primeCounting 62773 := by
  exact count_list [62233, 62273, 62297, 62299, 62303, 62311, 62323, 62327, 62347, 62351, 62383, 62401, 62417, 62423, 62459, 62467, 62473, 62477, 62483, 62497, 62501, 62507, 62533, 62539, 62549, 62563, 62581, 62591, 62597, 62603, 62617, 62627, 62633, 62639, 62653, 62659, 62683, 62687, 62701, 62723, 62731, 62743, 62753, 62761, 62773] 62219 6255 62773
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6255

set_option maxHeartbeats 2000000 in
lemma cp6301 : 6301 ≤ Nat.primeCounting 62791 := by
  exact count_list [62791] 62773 6300 62791
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6300

set_option maxHeartbeats 2000000 in
lemma cp6341 : 6341 ≤ Nat.primeCounting 63299 := by
  exact count_list [62801, 62819, 62827, 62851, 62861, 62869, 62873, 62897, 62903, 62921, 62927, 62929, 62939, 62969, 62971, 62981, 62983, 62987, 62989, 63029, 63031, 63059, 63067, 63073, 63079, 63097, 63103, 63113, 63127, 63131, 63149, 63179, 63197, 63199, 63211, 63241, 63247, 63277, 63281, 63299] 62791 6301 63299
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6301

set_option maxHeartbeats 2000000 in
lemma cp6394 : 6394 ≤ Nat.primeCounting 63761 := by
  exact count_list [63311, 63313, 63317, 63331, 63337, 63347, 63353, 63361, 63367, 63377, 63389, 63391, 63397, 63409, 63419, 63421, 63439, 63443, 63463, 63467, 63473, 63487, 63493, 63499, 63521, 63527, 63533, 63541, 63559, 63577, 63587, 63589, 63599, 63601, 63607, 63611, 63617, 63629, 63647, 63649, 63659, 63667, 63671, 63689, 63691, 63697, 63703, 63709, 63719, 63727, 63737, 63743, 63761] 63299 6341 63761
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6341

set_option maxHeartbeats 2000000 in
lemma cp6400 : 6400 ≤ Nat.primeCounting 63809 := by
  exact count_list [63773, 63781, 63793, 63799, 63803, 63809] 63761 6394 63809
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6394

set_option maxHeartbeats 2000000 in
lemma cp6442 : 6442 ≤ Nat.primeCounting 64333 := by
  exact count_list [63823, 63839, 63841, 63853, 63857, 63863, 63901, 63907, 63913, 63929, 63949, 63977, 63997, 64007, 64013, 64019, 64033, 64037, 64063, 64067, 64081, 64091, 64109, 64123, 64151, 64153, 64157, 64171, 64187, 64189, 64217, 64223, 64231, 64237, 64271, 64279, 64283, 64301, 64303, 64319, 64327, 64333] 63809 6400 64333
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6400

set_option maxHeartbeats 2000000 in
lemma cp6484 : 6484 ≤ Nat.primeCounting 64879 := by
  exact count_list [64373, 64381, 64399, 64403, 64433, 64439, 64451, 64453, 64483, 64489, 64499, 64513, 64553, 64567, 64577, 64579, 64591, 64601, 64609, 64613, 64621, 64627, 64633, 64661, 64663, 64667, 64679, 64693, 64709, 64717, 64747, 64763, 64781, 64783, 64793, 64811, 64817, 64849, 64853, 64871, 64877, 64879] 64333 6442 64879
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6442

set_option maxHeartbeats 2000000 in
lemma cp6500 : 6500 ≤ Nat.primeCounting 65063 := by
  exact count_list [64891, 64901, 64919, 64921, 64927, 64937, 64951, 64969, 64997, 65003, 65011, 65027, 65029, 65033, 65053, 65063] 64879 6484 65063
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6484

set_option maxHeartbeats 2000000 in
lemma cp6528 : 6528 ≤ Nat.primeCounting 65357 := by
  exact count_list [65071, 65089, 65099, 65101, 65111, 65119, 65123, 65129, 65141, 65147, 65167, 65171, 65173, 65179, 65183, 65203, 65213, 65239, 65257, 65267, 65269, 65287, 65293, 65309, 65323, 65327, 65353, 65357] 65063 6500 65357
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6500

set_option maxHeartbeats 2000000 in
lemma cp6579 : 6579 ≤ Nat.primeCounting 65851 := by
  exact count_list [65371, 65381, 65393, 65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497, 65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851] 65357 6528 65851
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6528

set_option maxHeartbeats 2000000 in
lemma cp6600 : 6600 ≤ Nat.primeCounting 66103 := by
  exact count_list [65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071, 66083, 66089, 66103] 65851 6579 66103
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6579

set_option maxHeartbeats 2000000 in
lemma cp6623 : 6623 ≤ Nat.primeCounting 66413 := by
  exact count_list [66107, 66109, 66137, 66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271, 66293, 66301, 66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413] 66103 6600 66413
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6600

set_option maxHeartbeats 2000000 in
lemma cp6666 : 6666 ≤ Nat.primeCounting 66889 := by
  exact count_list [66431, 66449, 66457, 66463, 66467, 66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653, 66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863, 66877, 66883, 66889] 66413 6623 66889
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6623

set_option maxHeartbeats 2000000 in
lemma cp6700 : 6700 ≤ Nat.primeCounting 67231 := by
  exact count_list [66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003, 67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079, 67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231] 66889 6666 67231
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6666

set_option maxHeartbeats 2000000 in
lemma cp6712 : 6712 ≤ Nat.primeCounting 67399 := by
  exact count_list [67247, 67261, 67271, 67273, 67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399] 67231 6700 67399
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6700

set_option maxHeartbeats 2000000 in
lemma cp6763 : 6763 ≤ Nat.primeCounting 67901 := by
  exact count_list [67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489, 67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679, 67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867, 67883, 67891, 67901] 67399 6712 67901
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6712

set_option maxHeartbeats 2000000 in
lemma cp6800 : 6800 ≤ Nat.primeCounting 68371 := by
  exact count_list [67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071, 68087, 68099, 68111, 68113, 68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281, 68311, 68329, 68351, 68371] 67901 6763 68371
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6763

set_option maxHeartbeats 2000000 in
lemma cp6809 : 6809 ≤ Nat.primeCounting 68483 := by
  exact count_list [68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477, 68483] 68371 6800 68483
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6800

set_option maxHeartbeats 2000000 in
lemma cp6855 : 6855 ≤ Nat.primeCounting 69001 := by
  exact count_list [68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611, 68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821, 68863, 68879, 68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001] 68483 6809 69001
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6809

set_option maxHeartbeats 2000000 in
lemma cp6900 : 6900 ≤ Nat.primeCounting 69493 := by
  exact count_list [69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151, 69163, 69191, 69193, 69197, 69203, 69221, 69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431, 69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493] 69001 6855 69493
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6855

set_option maxHeartbeats 2000000 in
lemma cp6902 : 6902 ≤ Nat.primeCounting 69499 := by
  exact count_list [69497, 69499] 69493 6900 69499
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6900

set_option maxHeartbeats 2000000 in
lemma cp6941 : 6941 ≤ Nat.primeCounting 70051 := by
  exact count_list [69539, 69557, 69593, 69623, 69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829, 69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051] 69499 6902 70051
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6902

set_option maxHeartbeats 2000000 in
lemma cp6985 : 6985 ≤ Nat.primeCounting 70489 := by
  exact count_list [70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229, 70237, 70241, 70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429, 70439, 70451, 70457, 70459, 70481, 70487, 70489] 70051 6941 70489
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6941

set_option maxHeartbeats 2000000 in
lemma cp7000 : 7000 ≤ Nat.primeCounting 70657 := by
  exact count_list [70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627, 70639, 70657] 70489 6985 70657
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp6985

set_option maxHeartbeats 2000000 in
lemma cp7031 : 7031 ≤ Nat.primeCounting 70991 := by
  exact count_list [70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823, 70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921, 70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991] 70657 7000 70991
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7000

set_option maxHeartbeats 2000000 in
lemma cp7083 : 7083 ≤ Nat.primeCounting 71503 := by
  exact count_list [70997, 70999, 71011, 71023, 71039, 71059, 71069, 71081, 71089, 71119, 71129, 71143, 71147, 71153, 71161, 71167, 71171, 71191, 71209, 71233, 71237, 71249, 71257, 71261, 71263, 71287, 71293, 71317, 71327, 71329, 71333, 71339, 71341, 71347, 71353, 71359, 71363, 71387, 71389, 71399, 71411, 71413, 71419, 71429, 71437, 71443, 71453, 71471, 71473, 71479, 71483, 71503] 70991 7031 71503
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7031

set_option maxHeartbeats 2000000 in
lemma cp7100 : 7100 ≤ Nat.primeCounting 71713 := by
  exact count_list [71527, 71537, 71549, 71551, 71563, 71569, 71593, 71597, 71633, 71647, 71663, 71671, 71693, 71699, 71707, 71711, 71713] 71503 7083 71713
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7083

set_option maxHeartbeats 2000000 in
lemma cp7135 : 7135 ≤ Nat.primeCounting 72077 := by
  exact count_list [71719, 71741, 71761, 71777, 71789, 71807, 71809, 71821, 71837, 71843, 71849, 71861, 71867, 71879, 71881, 71887, 71899, 71909, 71917, 71933, 71941, 71947, 71963, 71971, 71983, 71987, 71993, 71999, 72019, 72031, 72043, 72047, 72053, 72073, 72077] 71713 7100 72077
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7100

set_option maxHeartbeats 2000000 in
lemma cp7187 : 7187 ≤ Nat.primeCounting 72673 := by
  exact count_list [72089, 72091, 72101, 72103, 72109, 72139, 72161, 72167, 72169, 72173, 72211, 72221, 72223, 72227, 72229, 72251, 72253, 72269, 72271, 72277, 72287, 72307, 72313, 72337, 72341, 72353, 72367, 72379, 72383, 72421, 72431, 72461, 72467, 72469, 72481, 72493, 72497, 72503, 72533, 72547, 72551, 72559, 72577, 72613, 72617, 72623, 72643, 72647, 72649, 72661, 72671, 72673] 72077 7135 72673
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7135

set_option maxHeartbeats 2000000 in
lemma cp7200 : 7200 ≤ Nat.primeCounting 72823 := by
  exact count_list [72679, 72689, 72701, 72707, 72719, 72727, 72733, 72739, 72763, 72767, 72797, 72817, 72823] 72673 7187 72823
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7187

set_option maxHeartbeats 2000000 in
lemma cp7237 : 7237 ≤ Nat.primeCounting 73259 := by
  exact count_list [72859, 72869, 72871, 72883, 72889, 72893, 72901, 72907, 72911, 72923, 72931, 72937, 72949, 72953, 72959, 72973, 72977, 72997, 73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141, 73181, 73189, 73237, 73243, 73259] 72823 7200 73259
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7200

set_option maxHeartbeats 2000000 in
lemma cp7287 : 7287 ≤ Nat.primeCounting 73823 := by
  exact count_list [73277, 73291, 73303, 73309, 73327, 73331, 73351, 73361, 73363, 73369, 73379, 73387, 73417, 73421, 73433, 73453, 73459, 73471, 73477, 73483, 73517, 73523, 73529, 73547, 73553, 73561, 73571, 73583, 73589, 73597, 73607, 73609, 73613, 73637, 73643, 73651, 73673, 73679, 73681, 73693, 73699, 73709, 73721, 73727, 73751, 73757, 73771, 73783, 73819, 73823] 73259 7237 73823
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7237

set_option maxHeartbeats 2000000 in
lemma cp7300 : 7300 ≤ Nat.primeCounting 73973 := by
  exact count_list [73847, 73849, 73859, 73867, 73877, 73883, 73897, 73907, 73939, 73943, 73951, 73961, 73973] 73823 7287 73973
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7287

set_option maxHeartbeats 2000000 in
lemma cp7339 : 7339 ≤ Nat.primeCounting 74383 := by
  exact count_list [73999, 74017, 74021, 74027, 74047, 74051, 74071, 74077, 74093, 74099, 74101, 74131, 74143, 74149, 74159, 74161, 74167, 74177, 74189, 74197, 74201, 74203, 74209, 74219, 74231, 74257, 74279, 74287, 74293, 74297, 74311, 74317, 74323, 74353, 74357, 74363, 74377, 74381, 74383] 73973 7300 74383
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7300

set_option maxHeartbeats 2000000 in
lemma cp7393 : 7393 ≤ Nat.primeCounting 74959 := by
  exact count_list [74411, 74413, 74419, 74441, 74449, 74453, 74471, 74489, 74507, 74509, 74521, 74527, 74531, 74551, 74561, 74567, 74573, 74587, 74597, 74609, 74611, 74623, 74653, 74687, 74699, 74707, 74713, 74717, 74719, 74729, 74731, 74747, 74759, 74761, 74771, 74779, 74797, 74821, 74827, 74831, 74843, 74857, 74861, 74869, 74873, 74887, 74891, 74897, 74903, 74923, 74929, 74933, 74941, 74959] 74383 7339 74959
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7339

set_option maxHeartbeats 2000000 in
lemma cp7400 : 7400 ≤ Nat.primeCounting 75079 := by
  exact count_list [75011, 75013, 75017, 75029, 75037, 75041, 75079] 74959 7393 75079
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7393

set_option maxHeartbeats 2000000 in
lemma cp7447 : 7447 ≤ Nat.primeCounting 75583 := by
  exact count_list [75083, 75109, 75133, 75149, 75161, 75167, 75169, 75181, 75193, 75209, 75211, 75217, 75223, 75227, 75239, 75253, 75269, 75277, 75289, 75307, 75323, 75329, 75337, 75347, 75353, 75367, 75377, 75389, 75391, 75401, 75403, 75407, 75431, 75437, 75479, 75503, 75511, 75521, 75527, 75533, 75539, 75541, 75553, 75557, 75571, 75577, 75583] 75079 7400 75583
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7400

set_option maxHeartbeats 2000000 in
lemma cp7500 : 7500 ≤ Nat.primeCounting 76207 := by
  exact count_list [75611, 75617, 75619, 75629, 75641, 75653, 75659, 75679, 75683, 75689, 75703, 75707, 75709, 75721, 75731, 75743, 75767, 75773, 75781, 75787, 75793, 75797, 75821, 75833, 75853, 75869, 75883, 75913, 75931, 75937, 75941, 75967, 75979, 75983, 75989, 75991, 75997, 76001, 76003, 76031, 76039, 76079, 76081, 76091, 76099, 76103, 76123, 76129, 76147, 76157, 76159, 76163, 76207] 75583 7447 76207
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7447

set_option maxHeartbeats 2000000 in
lemma cp7551 : 7551 ≤ Nat.primeCounting 76801 := by
  exact count_list [76213, 76231, 76243, 76249, 76253, 76259, 76261, 76283, 76289, 76303, 76333, 76343, 76367, 76369, 76379, 76387, 76403, 76421, 76423, 76441, 76463, 76471, 76481, 76487, 76493, 76507, 76511, 76519, 76537, 76541, 76543, 76561, 76579, 76597, 76603, 76607, 76631, 76649, 76651, 76667, 76673, 76679, 76697, 76717, 76733, 76753, 76757, 76771, 76777, 76781, 76801] 76207 7500 76801
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7500

set_option maxHeartbeats 2000000 in
lemma cp7600 : 7600 ≤ Nat.primeCounting 77351 := by
  exact count_list [76819, 76829, 76831, 76837, 76847, 76871, 76873, 76883, 76907, 76913, 76919, 76943, 76949, 76961, 76963, 76991, 77003, 77017, 77023, 77029, 77041, 77047, 77069, 77081, 77093, 77101, 77137, 77141, 77153, 77167, 77171, 77191, 77201, 77213, 77237, 77239, 77243, 77249, 77261, 77263, 77267, 77269, 77279, 77291, 77317, 77323, 77339, 77347, 77351] 76801 7551 77351
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7551

set_option maxHeartbeats 2000000 in
lemma cp7604 : 7604 ≤ Nat.primeCounting 77383 := by
  exact count_list [77359, 77369, 77377, 77383] 77351 7600 77383
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7600

set_option maxHeartbeats 2000000 in
lemma cp7661 : 7661 ≤ Nat.primeCounting 77983 := by
  exact count_list [77417, 77419, 77431, 77447, 77471, 77477, 77479, 77489, 77491, 77509, 77513, 77521, 77527, 77543, 77549, 77551, 77557, 77563, 77569, 77573, 77587, 77591, 77611, 77617, 77621, 77641, 77647, 77659, 77681, 77687, 77689, 77699, 77711, 77713, 77719, 77723, 77731, 77743, 77747, 77761, 77773, 77783, 77797, 77801, 77813, 77839, 77849, 77863, 77867, 77893, 77899, 77929, 77933, 77951, 77969, 77977, 77983] 77383 7604 77983
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7604

set_option maxHeartbeats 2000000 in
lemma cp7700 : 7700 ≤ Nat.primeCounting 78479 := by
  exact count_list [77999, 78007, 78017, 78031, 78041, 78049, 78059, 78079, 78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173, 78179, 78191, 78193, 78203, 78229, 78233, 78241, 78259, 78277, 78283, 78301, 78307, 78311, 78317, 78341, 78347, 78367, 78401, 78427, 78437, 78439, 78467, 78479] 77983 7661 78479
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7661

set_option maxHeartbeats 2000000 in
lemma cp7715 : 7715 ≤ Nat.primeCounting 78623 := by
  exact count_list [78487, 78497, 78509, 78511, 78517, 78539, 78541, 78553, 78569, 78571, 78577, 78583, 78593, 78607, 78623] 78479 7700 78623
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7700

set_option maxHeartbeats 2000000 in
lemma cp7766 : 7766 ≤ Nat.primeCounting 79241 := by
  exact count_list [78643, 78649, 78653, 78691, 78697, 78707, 78713, 78721, 78737, 78779, 78781, 78787, 78791, 78797, 78803, 78809, 78823, 78839, 78853, 78857, 78877, 78887, 78889, 78893, 78901, 78919, 78929, 78941, 78977, 78979, 78989, 79031, 79039, 79043, 79063, 79087, 79103, 79111, 79133, 79139, 79147, 79151, 79153, 79159, 79181, 79187, 79193, 79201, 79229, 79231, 79241] 78623 7715 79241
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7715

set_option maxHeartbeats 2000000 in
lemma cp7800 : 7800 ≤ Nat.primeCounting 79621 := by
  exact count_list [79259, 79273, 79279, 79283, 79301, 79309, 79319, 79333, 79337, 79349, 79357, 79367, 79379, 79393, 79397, 79399, 79411, 79423, 79427, 79433, 79451, 79481, 79493, 79531, 79537, 79549, 79559, 79561, 79579, 79589, 79601, 79609, 79613, 79621] 79241 7766 79621
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7766

set_option maxHeartbeats 2000000 in
lemma cp7819 : 7819 ≤ Nat.primeCounting 79829 := by
  exact count_list [79627, 79631, 79633, 79657, 79669, 79687, 79691, 79693, 79697, 79699, 79757, 79769, 79777, 79801, 79811, 79813, 79817, 79823, 79829] 79621 7800 79829
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7800

set_option maxHeartbeats 2000000 in
lemma cp7873 : 7873 ≤ Nat.primeCounting 80429 := by
  exact count_list [79841, 79843, 79847, 79861, 79867, 79873, 79889, 79901, 79903, 79907, 79939, 79943, 79967, 79973, 79979, 79987, 79997, 79999, 80021, 80039, 80051, 80071, 80077, 80107, 80111, 80141, 80147, 80149, 80153, 80167, 80173, 80177, 80191, 80207, 80209, 80221, 80231, 80233, 80239, 80251, 80263, 80273, 80279, 80287, 80309, 80317, 80329, 80341, 80347, 80363, 80369, 80387, 80407, 80429] 79829 7819 80429
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7819

set_option maxHeartbeats 2000000 in
lemma cp7900 : 7900 ≤ Nat.primeCounting 80713 := by
  exact count_list [80447, 80449, 80471, 80473, 80489, 80491, 80513, 80527, 80537, 80557, 80567, 80599, 80603, 80611, 80621, 80627, 80629, 80651, 80657, 80669, 80671, 80677, 80681, 80683, 80687, 80701, 80713] 80429 7873 80713
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7873

set_option maxHeartbeats 2000000 in
lemma cp7935 : 7935 ≤ Nat.primeCounting 81049 := by
  exact count_list [80737, 80747, 80749, 80761, 80777, 80779, 80783, 80789, 80803, 80809, 80819, 80831, 80833, 80849, 80863, 80897, 80909, 80911, 80917, 80923, 80929, 80933, 80953, 80963, 80989, 81001, 81013, 81017, 81019, 81023, 81031, 81041, 81043, 81047, 81049] 80713 7900 81049
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7900

set_option maxHeartbeats 2000000 in
lemma cp7996 : 7996 ≤ Nat.primeCounting 81749 := by
  exact count_list [81071, 81077, 81083, 81097, 81101, 81119, 81131, 81157, 81163, 81173, 81181, 81197, 81199, 81203, 81223, 81233, 81239, 81281, 81283, 81293, 81299, 81307, 81331, 81343, 81349, 81353, 81359, 81371, 81373, 81401, 81409, 81421, 81439, 81457, 81463, 81509, 81517, 81527, 81533, 81547, 81551, 81553, 81559, 81563, 81569, 81611, 81619, 81629, 81637, 81647, 81649, 81667, 81671, 81677, 81689, 81701, 81703, 81707, 81727, 81737, 81749] 81049 7935 81749
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7935

set_option maxHeartbeats 2000000 in
lemma cp8000 : 8000 ≤ Nat.primeCounting 81799 := by
  exact count_list [81761, 81769, 81773, 81799] 81749 7996 81799
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp7996

set_option maxHeartbeats 2000000 in
lemma cp8057 : 8057 ≤ Nat.primeCounting 82421 := by
  exact count_list [81817, 81839, 81847, 81853, 81869, 81883, 81899, 81901, 81919, 81929, 81931, 81937, 81943, 81953, 81967, 81971, 81973, 82003, 82007, 82009, 82013, 82021, 82031, 82037, 82039, 82051, 82067, 82073, 82129, 82139, 82141, 82153, 82163, 82171, 82183, 82189, 82193, 82207, 82217, 82219, 82223, 82231, 82237, 82241, 82261, 82267, 82279, 82301, 82307, 82339, 82349, 82351, 82361, 82373, 82387, 82393, 82421] 81799 8000 82421
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8000

set_option maxHeartbeats 2000000 in
lemma cp8100 : 8100 ≤ Nat.primeCounting 82891 := by
  exact count_list [82457, 82463, 82469, 82471, 82483, 82487, 82493, 82499, 82507, 82529, 82531, 82549, 82559, 82561, 82567, 82571, 82591, 82601, 82609, 82613, 82619, 82633, 82651, 82657, 82699, 82721, 82723, 82727, 82729, 82757, 82759, 82763, 82781, 82787, 82793, 82799, 82811, 82813, 82837, 82847, 82883, 82889, 82891] 82421 8057 82891
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8057

set_option maxHeartbeats 2000000 in
lemma cp8119 : 8119 ≤ Nat.primeCounting 83137 := by
  exact count_list [82903, 82913, 82939, 82963, 82981, 82997, 83003, 83009, 83023, 83047, 83059, 83063, 83071, 83077, 83089, 83093, 83101, 83117, 83137] 82891 8100 83137
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8100

set_option maxHeartbeats 2000000 in
lemma cp8179 : 8179 ≤ Nat.primeCounting 83857 := by
  exact count_list [83177, 83203, 83207, 83219, 83221, 83227, 83231, 83233, 83243, 83257, 83267, 83269, 83273, 83299, 83311, 83339, 83341, 83357, 83383, 83389, 83399, 83401, 83407, 83417, 83423, 83431, 83437, 83443, 83449, 83459, 83471, 83477, 83497, 83537, 83557, 83561, 83563, 83579, 83591, 83597, 83609, 83617, 83621, 83639, 83641, 83653, 83663, 83689, 83701, 83717, 83719, 83737, 83761, 83773, 83777, 83791, 83813, 83833, 83843, 83857] 83137 8119 83857
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8119

set_option maxHeartbeats 2000000 in
lemma cp8200 : 8200 ≤ Nat.primeCounting 84127 := by
  exact count_list [83869, 83873, 83891, 83903, 83911, 83921, 83933, 83939, 83969, 83983, 83987, 84011, 84017, 84047, 84053, 84059, 84061, 84067, 84089, 84121, 84127] 83857 8179 84127
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8179

set_option maxHeartbeats 2000000 in
lemma cp8242 : 8242 ≤ Nat.primeCounting 84533 := by
  exact count_list [84131, 84137, 84143, 84163, 84179, 84181, 84191, 84199, 84211, 84221, 84223, 84229, 84239, 84247, 84263, 84299, 84307, 84313, 84317, 84319, 84347, 84349, 84377, 84389, 84391, 84401, 84407, 84421, 84431, 84437, 84443, 84449, 84457, 84463, 84467, 84481, 84499, 84503, 84509, 84521, 84523, 84533] 84127 8200 84533
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8200

set_option maxHeartbeats 2000000 in
lemma cp8300 : 8300 ≤ Nat.primeCounting 85237 := by
  exact count_list [84551, 84559, 84589, 84629, 84631, 84649, 84653, 84659, 84673, 84691, 84697, 84701, 84713, 84719, 84731, 84737, 84751, 84761, 84787, 84793, 84809, 84811, 84827, 84857, 84859, 84869, 84871, 84913, 84919, 84947, 84961, 84967, 84977, 84979, 84991, 85009, 85021, 85027, 85037, 85049, 85061, 85081, 85087, 85091, 85093, 85103, 85109, 85121, 85133, 85147, 85159, 85193, 85199, 85201, 85213, 85223, 85229, 85237] 84533 8242 85237
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8242

set_option maxHeartbeats 2000000 in
lemma cp8303 : 8303 ≤ Nat.primeCounting 85259 := by
  exact count_list [85243, 85247, 85259] 85237 8300 85259
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8300

set_option maxHeartbeats 2000000 in
lemma cp8360 : 8360 ≤ Nat.primeCounting 85933 := by
  exact count_list [85297, 85303, 85313, 85331, 85333, 85361, 85363, 85369, 85381, 85411, 85427, 85429, 85439, 85447, 85451, 85453, 85469, 85487, 85513, 85517, 85523, 85531, 85549, 85571, 85577, 85597, 85601, 85607, 85619, 85621, 85627, 85639, 85643, 85661, 85667, 85669, 85691, 85703, 85711, 85717, 85733, 85751, 85781, 85793, 85817, 85819, 85829, 85831, 85837, 85843, 85847, 85853, 85889, 85903, 85909, 85931, 85933] 85259 8303 85933
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8303

set_option maxHeartbeats 2000000 in
lemma cp8400 : 8400 ≤ Nat.primeCounting 86371 := by
  exact count_list [85991, 85999, 86011, 86017, 86027, 86029, 86069, 86077, 86083, 86111, 86113, 86117, 86131, 86137, 86143, 86161, 86171, 86179, 86183, 86197, 86201, 86209, 86239, 86243, 86249, 86257, 86263, 86269, 86287, 86291, 86293, 86297, 86311, 86323, 86341, 86351, 86353, 86357, 86369, 86371] 85933 8360 86371
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8360

set_option maxHeartbeats 2000000 in
lemma cp8421 : 8421 ≤ Nat.primeCounting 86599 := by
  exact count_list [86381, 86389, 86399, 86413, 86423, 86441, 86453, 86461, 86467, 86477, 86491, 86501, 86509, 86531, 86533, 86539, 86561, 86573, 86579, 86587, 86599] 86371 8400 86599
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8400

set_option maxHeartbeats 2000000 in
lemma cp8479 : 8479 ≤ Nat.primeCounting 87317 := by
  exact count_list [86627, 86629, 86677, 86689, 86693, 86711, 86719, 86729, 86743, 86753, 86767, 86771, 86783, 86813, 86837, 86843, 86851, 86857, 86861, 86869, 86923, 86927, 86929, 86939, 86951, 86959, 86969, 86981, 86993, 87011, 87013, 87037, 87041, 87049, 87071, 87083, 87103, 87107, 87119, 87121, 87133, 87149, 87151, 87179, 87181, 87187, 87211, 87221, 87223, 87251, 87253, 87257, 87277, 87281, 87293, 87299, 87313, 87317] 86599 8421 87317
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8421

set_option maxHeartbeats 2000000 in
lemma cp8500 : 8500 ≤ Nat.primeCounting 87553 := by
  exact count_list [87323, 87337, 87359, 87383, 87403, 87407, 87421, 87427, 87433, 87443, 87473, 87481, 87491, 87509, 87511, 87517, 87523, 87539, 87541, 87547, 87553] 87317 8479 87553
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8479

set_option maxHeartbeats 2000000 in
lemma cp8542 : 8542 ≤ Nat.primeCounting 87977 := by
  exact count_list [87557, 87559, 87583, 87587, 87589, 87613, 87623, 87629, 87631, 87641, 87643, 87649, 87671, 87679, 87683, 87691, 87697, 87701, 87719, 87721, 87739, 87743, 87751, 87767, 87793, 87797, 87803, 87811, 87833, 87853, 87869, 87877, 87881, 87887, 87911, 87917, 87931, 87943, 87959, 87961, 87973, 87977] 87553 8500 87977
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8500

set_option maxHeartbeats 2000000 in
lemma cp8591 : 8591 ≤ Nat.primeCounting 88681 := by
  exact count_list [87991, 88001, 88003, 88007, 88019, 88037, 88069, 88079, 88093, 88117, 88129, 88169, 88177, 88211, 88223, 88237, 88241, 88259, 88261, 88289, 88301, 88321, 88327, 88337, 88339, 88379, 88397, 88411, 88423, 88427, 88463, 88469, 88471, 88493, 88499, 88513, 88523, 88547, 88589, 88591, 88607, 88609, 88643, 88651, 88657, 88661, 88663, 88667, 88681] 87977 8542 88681
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8542

set_option maxHeartbeats 2000000 in
lemma cp8600 : 8600 ≤ Nat.primeCounting 88801 := by
  exact count_list [88721, 88729, 88741, 88747, 88771, 88789, 88793, 88799, 88801] 88681 8591 88801
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8591

set_option maxHeartbeats 2000000 in
lemma cp8647 : 8647 ≤ Nat.primeCounting 89273 := by
  exact count_list [88807, 88811, 88813, 88817, 88819, 88843, 88853, 88861, 88867, 88873, 88883, 88897, 88903, 88919, 88937, 88951, 88969, 88993, 88997, 89003, 89009, 89017, 89021, 89041, 89051, 89057, 89069, 89071, 89083, 89087, 89101, 89107, 89113, 89119, 89123, 89137, 89153, 89189, 89203, 89209, 89213, 89227, 89231, 89237, 89261, 89269, 89273] 88801 8600 89273
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8600

set_option maxHeartbeats 2000000 in
lemma cp8700 : 8700 ≤ Nat.primeCounting 89849 := by
  exact count_list [89293, 89303, 89317, 89329, 89363, 89371, 89381, 89387, 89393, 89399, 89413, 89417, 89431, 89443, 89449, 89459, 89477, 89491, 89501, 89513, 89519, 89521, 89527, 89533, 89561, 89563, 89567, 89591, 89597, 89599, 89603, 89611, 89627, 89633, 89653, 89657, 89659, 89669, 89671, 89681, 89689, 89753, 89759, 89767, 89779, 89783, 89797, 89809, 89819, 89821, 89833, 89839, 89849] 89273 8647 89849
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8647

set_option maxHeartbeats 2000000 in
lemma cp8707 : 8707 ≤ Nat.primeCounting 89923 := by
  exact count_list [89867, 89891, 89897, 89899, 89909, 89917, 89923] 89849 8700 89923
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8700

set_option maxHeartbeats 2000000 in
lemma cp8769 : 8769 ≤ Nat.primeCounting 90599 := by
  exact count_list [89939, 89959, 89963, 89977, 89983, 89989, 90001, 90007, 90011, 90017, 90019, 90023, 90031, 90053, 90059, 90067, 90071, 90073, 90089, 90107, 90121, 90127, 90149, 90163, 90173, 90187, 90191, 90197, 90199, 90203, 90217, 90227, 90239, 90247, 90263, 90271, 90281, 90289, 90313, 90353, 90359, 90371, 90373, 90379, 90397, 90401, 90403, 90407, 90437, 90439, 90469, 90473, 90481, 90499, 90511, 90523, 90527, 90529, 90533, 90547, 90583, 90599] 89923 8707 90599
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8707

set_option maxHeartbeats 2000000 in
lemma cp8800 : 8800 ≤ Nat.primeCounting 90977 := by
  exact count_list [90617, 90619, 90631, 90641, 90647, 90659, 90677, 90679, 90697, 90703, 90709, 90731, 90749, 90787, 90793, 90803, 90821, 90823, 90833, 90841, 90847, 90863, 90887, 90901, 90907, 90911, 90917, 90931, 90947, 90971, 90977] 90599 8769 90977
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8769

set_option maxHeartbeats 2000000 in
lemma cp8831 : 8831 ≤ Nat.primeCounting 91309 := by
  exact count_list [90989, 90997, 91009, 91019, 91033, 91079, 91081, 91097, 91099, 91121, 91127, 91129, 91139, 91141, 91151, 91153, 91159, 91163, 91183, 91193, 91199, 91229, 91237, 91243, 91249, 91253, 91283, 91291, 91297, 91303, 91309] 90977 8800 91309
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8800

set_option maxHeartbeats 2000000 in
lemma cp8890 : 8890 ≤ Nat.primeCounting 92033 := by
  exact count_list [91331, 91367, 91369, 91373, 91381, 91387, 91393, 91397, 91411, 91423, 91433, 91453, 91457, 91459, 91463, 91493, 91499, 91513, 91529, 91541, 91571, 91573, 91577, 91583, 91591, 91621, 91631, 91639, 91673, 91691, 91703, 91711, 91733, 91753, 91757, 91771, 91781, 91801, 91807, 91811, 91813, 91823, 91837, 91841, 91867, 91873, 91909, 91921, 91939, 91943, 91951, 91957, 91961, 91967, 91969, 91997, 92003, 92009, 92033] 91309 8831 92033
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8831

set_option maxHeartbeats 2000000 in
lemma cp8900 : 8900 ≤ Nat.primeCounting 92173 := by
  exact count_list [92041, 92051, 92077, 92083, 92107, 92111, 92119, 92143, 92153, 92173] 92033 8890 92173
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8890

set_option maxHeartbeats 2000000 in
lemma cp8958 : 8958 ≤ Nat.primeCounting 92723 := by
  exact count_list [92177, 92179, 92189, 92203, 92219, 92221, 92227, 92233, 92237, 92243, 92251, 92269, 92297, 92311, 92317, 92333, 92347, 92353, 92357, 92363, 92369, 92377, 92381, 92383, 92387, 92399, 92401, 92413, 92419, 92431, 92459, 92461, 92467, 92479, 92489, 92503, 92507, 92551, 92557, 92567, 92569, 92581, 92593, 92623, 92627, 92639, 92641, 92647, 92657, 92669, 92671, 92681, 92683, 92693, 92699, 92707, 92717, 92723] 92173 8900 92723
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8900

set_option maxHeartbeats 2000000 in
lemma cp9000 : 9000 ≤ Nat.primeCounting 93179 := by
  exact count_list [92737, 92753, 92761, 92767, 92779, 92789, 92791, 92801, 92809, 92821, 92831, 92849, 92857, 92861, 92863, 92867, 92893, 92899, 92921, 92927, 92941, 92951, 92957, 92959, 92987, 92993, 93001, 93047, 93053, 93059, 93077, 93083, 93089, 93097, 93103, 93113, 93131, 93133, 93139, 93151, 93169, 93179] 92723 8958 93179
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp8958

set_option maxHeartbeats 2000000 in
lemma cp9030 : 9030 ≤ Nat.primeCounting 93497 := by
  exact count_list [93187, 93199, 93229, 93239, 93241, 93251, 93253, 93257, 93263, 93281, 93283, 93287, 93307, 93319, 93323, 93329, 93337, 93371, 93377, 93383, 93407, 93419, 93427, 93463, 93479, 93481, 93487, 93491, 93493, 93497] 93179 9000 93497
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9000

set_option maxHeartbeats 2000000 in
lemma cp9096 : 9096 ≤ Nat.primeCounting 94321 := by
  exact count_list [93503, 93523, 93529, 93553, 93557, 93559, 93563, 93581, 93601, 93607, 93629, 93637, 93683, 93701, 93703, 93719, 93739, 93761, 93763, 93787, 93809, 93811, 93827, 93851, 93871, 93887, 93889, 93893, 93901, 93911, 93913, 93923, 93937, 93941, 93949, 93967, 93971, 93979, 93983, 93997, 94007, 94009, 94033, 94049, 94057, 94063, 94079, 94099, 94109, 94111, 94117, 94121, 94151, 94153, 94169, 94201, 94207, 94219, 94229, 94253, 94261, 94273, 94291, 94307, 94309, 94321] 93497 9030 94321
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9030

set_option maxHeartbeats 2000000 in
lemma cp9100 : 9100 ≤ Nat.primeCounting 94349 := by
  exact count_list [94327, 94331, 94343, 94349] 94321 9096 94349
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9096

set_option maxHeartbeats 2000000 in
lemma cp9167 : 9167 ≤ Nat.primeCounting 95093 := by
  exact count_list [94351, 94379, 94397, 94399, 94421, 94427, 94433, 94439, 94441, 94447, 94463, 94477, 94483, 94513, 94529, 94531, 94541, 94543, 94547, 94559, 94561, 94573, 94583, 94597, 94603, 94613, 94621, 94649, 94651, 94687, 94693, 94709, 94723, 94727, 94747, 94771, 94777, 94781, 94789, 94793, 94811, 94819, 94823, 94837, 94841, 94847, 94849, 94873, 94889, 94903, 94907, 94933, 94949, 94951, 94961, 94993, 94999, 95003, 95009, 95021, 95027, 95063, 95071, 95083, 95087, 95089, 95093] 94349 9100 95093
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9100

set_option maxHeartbeats 2000000 in
lemma cp9200 : 9200 ≤ Nat.primeCounting 95441 := by
  exact count_list [95101, 95107, 95111, 95131, 95143, 95153, 95177, 95189, 95191, 95203, 95213, 95219, 95231, 95233, 95239, 95257, 95261, 95267, 95273, 95279, 95287, 95311, 95317, 95327, 95339, 95369, 95383, 95393, 95401, 95413, 95419, 95429, 95441] 95093 9167 95441
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9167

set_option maxHeartbeats 2000000 in
lemma cp9243 : 9243 ≤ Nat.primeCounting 95911 := by
  exact count_list [95443, 95461, 95467, 95471, 95479, 95483, 95507, 95527, 95531, 95539, 95549, 95561, 95569, 95581, 95597, 95603, 95617, 95621, 95629, 95633, 95651, 95701, 95707, 95713, 95717, 95723, 95731, 95737, 95747, 95773, 95783, 95789, 95791, 95801, 95803, 95813, 95819, 95857, 95869, 95873, 95881, 95891, 95911] 95441 9200 95911
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9200

set_option maxHeartbeats 2000000 in
lemma cp9300 : 9300 ≤ Nat.primeCounting 96581 := by
  exact count_list [95917, 95923, 95929, 95947, 95957, 95959, 95971, 95987, 95989, 96001, 96013, 96017, 96043, 96053, 96059, 96079, 96097, 96137, 96149, 96157, 96167, 96179, 96181, 96199, 96211, 96221, 96223, 96233, 96259, 96263, 96269, 96281, 96289, 96293, 96323, 96329, 96331, 96337, 96353, 96377, 96401, 96419, 96431, 96443, 96451, 96457, 96461, 96469, 96479, 96487, 96493, 96497, 96517, 96527, 96553, 96557, 96581] 95911 9243 96581
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9243

set_option maxHeartbeats 2000000 in
lemma cp9317 : 9317 ≤ Nat.primeCounting 96779 := by
  exact count_list [96587, 96589, 96601, 96643, 96661, 96667, 96671, 96697, 96703, 96731, 96737, 96739, 96749, 96757, 96763, 96769, 96779] 96581 9300 96779
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9300

set_option maxHeartbeats 2000000 in
lemma cp9389 : 9389 ≤ Nat.primeCounting 97613 := by
  exact count_list [96787, 96797, 96799, 96821, 96823, 96827, 96847, 96851, 96857, 96893, 96907, 96911, 96931, 96953, 96959, 96973, 96979, 96989, 96997, 97001, 97003, 97007, 97021, 97039, 97073, 97081, 97103, 97117, 97127, 97151, 97157, 97159, 97169, 97171, 97177, 97187, 97213, 97231, 97241, 97259, 97283, 97301, 97303, 97327, 97367, 97369, 97373, 97379, 97381, 97387, 97397, 97423, 97429, 97441, 97453, 97459, 97463, 97499, 97501, 97511, 97523, 97547, 97549, 97553, 97561, 97571, 97577, 97579, 97583, 97607, 97609, 97613] 96779 9317 97613
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9317

set_option maxHeartbeats 2000000 in
lemma cp9400 : 9400 ≤ Nat.primeCounting 97813 := by
  exact count_list [97649, 97651, 97673, 97687, 97711, 97729, 97771, 97777, 97787, 97789, 97813] 97613 9389 97813
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9389

set_option maxHeartbeats 2000000 in
lemma cp9458 : 9458 ≤ Nat.primeCounting 98479 := by
  exact count_list [97829, 97841, 97843, 97847, 97849, 97859, 97861, 97871, 97879, 97883, 97919, 97927, 97931, 97943, 97961, 97967, 97973, 97987, 98009, 98011, 98017, 98041, 98047, 98057, 98081, 98101, 98123, 98129, 98143, 98179, 98207, 98213, 98221, 98227, 98251, 98257, 98269, 98297, 98299, 98317, 98321, 98323, 98327, 98347, 98369, 98377, 98387, 98389, 98407, 98411, 98419, 98429, 98443, 98453, 98459, 98467, 98473, 98479] 97813 9400 98479
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9400

set_option maxHeartbeats 2000000 in
lemma cp9500 : 9500 ≤ Nat.primeCounting 98947 := by
  exact count_list [98491, 98507, 98519, 98533, 98543, 98561, 98563, 98573, 98597, 98621, 98627, 98639, 98641, 98663, 98669, 98689, 98711, 98713, 98717, 98729, 98731, 98737, 98773, 98779, 98801, 98807, 98809, 98837, 98849, 98867, 98869, 98873, 98887, 98893, 98897, 98899, 98909, 98911, 98927, 98929, 98939, 98947] 98479 9458 98947
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9458

set_option maxHeartbeats 2000000 in
lemma cp9531 : 9531 ≤ Nat.primeCounting 99277 := by
  exact count_list [98953, 98963, 98981, 98993, 98999, 99013, 99017, 99023, 99041, 99053, 99079, 99083, 99089, 99103, 99109, 99119, 99131, 99133, 99137, 99139, 99149, 99173, 99181, 99191, 99223, 99233, 99241, 99251, 99257, 99259, 99277] 98947 9500 99277
    (by decide) (by norm_num [List.forall_mem_cons])
    (by norm_num [List.forall_mem_cons]) (by norm_num [List.forall_mem_cons])
    (by norm_num) cp9500

lemma bound0 (n : ℕ) (hl : 5393 ≤ n) (hh : n ≤ 5398) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 4 0
  norm_num at hs
  have ht := log_lower (x := (5393:ℝ)) (b := 5184) (by norm_num) (by norm_num)
  have hq : (454432975290283 / 52885000000000 : ℝ) ≤ Real.log (5393:ℝ) := by linarith
  exact interval 5393 5398 711 n (454432975290283 / 52885000000000 : ℝ) (by norm_num) hl hh
    (cp711.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound1 (n : ℕ) (hl : 5399 ≤ n) (hh : n ≤ 5406) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 4 0
  norm_num at hs
  have ht := log_lower (x := (5399:ℝ)) (b := 5184) (by norm_num) (by norm_num)
  have hq : (454749575257357 / 52915000000000 : ℝ) ≤ Real.log (5399:ℝ) := by linarith
  exact interval 5399 5406 712 n (454749575257357 / 52915000000000 : ℝ) (by norm_num) hl hh
    (cp712.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound2 (n : ℕ) (hl : 5407 ≤ n) (hh : n ≤ 5415) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5407:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (92891024774417 / 10807000000000 : ℝ) ≤ Real.log (5407:ℝ) := by linarith
  exact interval 5407 5415 713 n (92891024774417 / 10807000000000 : ℝ) (by norm_num) hl hh
    (cp713.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound3 (n : ℕ) (hl : 5416 ≤ n) (hh : n ≤ 5424) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5416:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (1452912065039 / 169000000000 : ℝ) ≤ Real.log (5416:ℝ) := by linarith
  exact interval 5416 5424 714 n (1452912065039 / 169000000000 : ℝ) (by norm_num) hl hh
    (cp714.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound4 (n : ℕ) (hl : 5425 ≤ n) (hh : n ≤ 5440) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5425:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (3723268782023 / 433000000000 : ℝ) ≤ Real.log (5425:ℝ) := by linarith
  exact interval 5425 5440 716 n (3723268782023 / 433000000000 : ℝ) (by norm_num) hl hh
    (cp716.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound5 (n : ℕ) (hl : 5441 ≤ n) (hh : n ≤ 5465) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5441:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (93251226018271 / 10841000000000 : ℝ) ≤ Real.log (5441:ℝ) := by linarith
  exact interval 5441 5465 719 n (93251226018271 / 10841000000000 : ℝ) (by norm_num) hl hh
    (cp719.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound6 (n : ℕ) (hl : 5466 ≤ n) (hh : n ≤ 5484) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5466:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (15586013312341 / 1811000000000 : ℝ) ≤ Real.log (5466:ℝ) := by linarith
  exact interval 5466 5484 721 n (15586013312341 / 1811000000000 : ℝ) (by norm_num) hl hh
    (cp721.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound7 (n : ℕ) (hl : 5485 ≤ n) (hh : n ≤ 5517) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5485:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (18743473760887 / 2177000000000 : ℝ) ≤ Real.log (5485:ℝ) := by linarith
  exact interval 5485 5517 725 n (18743473760887 / 2177000000000 : ℝ) (by norm_num) hl hh
    (cp725.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound8 (n : ℕ) (hl : 5518 ≤ n) (hh : n ≤ 5544) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5518:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (47033487947029 / 5459000000000 : ℝ) ≤ Real.log (5518:ℝ) := by linarith
  exact interval 5518 5544 728 n (47033487947029 / 5459000000000 : ℝ) (by norm_num) hl hh
    (cp728.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound9 (n : ℕ) (hl : 5545 ≤ n) (hh : n ≤ 5578) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5545:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (18870603611659 / 2189000000000 : ℝ) ≤ Real.log (5545:ℝ) := by linarith
  exact interval 5545 5578 732 n (18870603611659 / 2189000000000 : ℝ) (by norm_num) hl hh
    (cp732.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound10 (n : ℕ) (hl : 5579 ≤ n) (hh : n ≤ 5613) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5579:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (94713219302149 / 10979000000000 : ℝ) ≤ Real.log (5579:ℝ) := by linarith
  exact interval 5579 5613 736 n (94713219302149 / 10979000000000 : ℝ) (by norm_num) hl hh
    (cp736.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound11 (n : ℕ) (hl : 5614 ≤ n) (hh : n ≤ 5633) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 2
  norm_num at hs
  have ht := log_lower (x := (5614:ℝ)) (b := 5400) (by norm_num) (by norm_num)
  have hq : (47542007350117 / 5507000000000 : ℝ) ≤ Real.log (5614:ℝ) := by linarith
  exact interval 5614 5633 738 n (47542007350117 / 5507000000000 : ℝ) (by norm_num) hl hh
    (cp738.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound12 (n : ℕ) (hl : 5634 ≤ n) (hh : n ≤ 5643) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 4
  norm_num at hs
  have ht := log_lower (x := (5634:ℝ)) (b := 5625) (by norm_num) (by norm_num)
  have hq : (54021776294881 / 6255000000000 : ℝ) ≤ Real.log (5634:ℝ) := by linarith
  exact interval 5634 5643 739 n (54021776294881 / 6255000000000 : ℝ) (by norm_num) hl hh
    (cp739.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound13 (n : ℕ) (hl : 5644 ≤ n) (hh : n ≤ 5660) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 4
  norm_num at hs
  have ht := log_lower (x := (5644:ℝ)) (b := 5625) (by norm_num) (by norm_num)
  have hq : (486727735465239 / 56345000000000 : ℝ) ≤ Real.log (5644:ℝ) := by linarith
  exact interval 5644 5660 741 n (486727735465239 / 56345000000000 : ℝ) (by norm_num) hl hh
    (cp741.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound14 (n : ℕ) (hl : 5661 ≤ n) (hh : n ≤ 5700) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 4
  norm_num at hs
  have ht := log_lower (x := (5661:ℝ)) (b := 5625) (by norm_num) (by norm_num)
  have hq : (27090650469137 / 3135000000000 : ℝ) ≤ Real.log (5661:ℝ) := by linarith
  exact interval 5661 5700 746 n (27090650469137 / 3135000000000 : ℝ) (by norm_num) hl hh
    (cp746.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound15 (n : ℕ) (hl : 5701 ≤ n) (hh : n ≤ 5743) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 4
  norm_num at hs
  have ht := log_lower (x := (5701:ℝ)) (b := 5625) (by norm_num) (by norm_num)
  have hq : (244879351844853 / 28315000000000 : ℝ) ≤ Real.log (5701:ℝ) := by linarith
  exact interval 5701 5743 751 n (244879351844853 / 28315000000000 : ℝ) (by norm_num) hl hh
    (cp751.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound16 (n : ℕ) (hl : 5744 ≤ n) (hh : n ≤ 5787) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 4
  norm_num at hs
  have ht := log_lower (x := (5744:ℝ)) (b := 5625) (by norm_num) (by norm_num)
  have hq : (492045223578339 / 56845000000000 : ℝ) ≤ Real.log (5744:ℝ) := by linarith
  exact interval 5744 5787 756 n (492045223578339 / 56845000000000 : ℝ) (by norm_num) hl hh
    (cp756.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound17 (n : ℕ) (hl : 5788 ≤ n) (hh : n ≤ 5816) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 2 1
  norm_num at hs
  have ht := log_lower (x := (5788:ℝ)) (b := 5760) (by norm_num) (by norm_num)
  have hq : (125058229866459 / 14435000000000 : ℝ) ≤ Real.log (5788:ℝ) := by linarith
  exact interval 5788 5816 759 n (125058229866459 / 14435000000000 : ℝ) (by norm_num) hl hh
    (cp759.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound18 (n : ℕ) (hl : 5817 ≤ n) (hh : n ≤ 5851) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 2 1
  norm_num at hs
  have ht := log_lower (x := (5817:ℝ)) (b := 5760) (by norm_num) (by norm_num)
  have hq : (167259476638263 / 19295000000000 : ℝ) ≤ Real.log (5817:ℝ) := by linarith
  exact interval 5817 5851 763 n (167259476638263 / 19295000000000 : ℝ) (by norm_num) hl hh
    (cp763.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound19 (n : ℕ) (hl : 5852 ≤ n) (hh : n ≤ 5901) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 0
  norm_num at hs
  have ht := log_lower (x := (5852:ℝ)) (b := 5832) (by norm_num) (by norm_num)
  have hq : (253383277092199 / 29210000000000 : ℝ) ≤ Real.log (5852:ℝ) := by linarith
  exact interval 5852 5901 769 n (253383277092199 / 29210000000000 : ℝ) (by norm_num) hl hh
    (cp769.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound20 (n : ℕ) (hl : 5902 ≤ n) (hh : n ≤ 5962) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 0
  norm_num at hs
  have ht := log_lower (x := (5902:ℝ)) (b := 5832) (by norm_num) (by norm_num)
  have hq : (509434333002373 / 58670000000000 : ℝ) ≤ Real.log (5902:ℝ) := by linarith
  exact interval 5902 5962 776 n (509434333002373 / 58670000000000 : ℝ) (by norm_num) hl hh
    (cp776.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound21 (n : ℕ) (hl : 5963 ≤ n) (hh : n ≤ 6008) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 0
  norm_num at hs
  have ht := log_lower (x := (5963:ℝ)) (b := 5832) (by norm_num) (by norm_num)
  have hq : (205075609264121 / 23590000000000 : ℝ) ≤ Real.log (5963:ℝ) := by linarith
  exact interval 5963 6008 781 n (205075609264121 / 23590000000000 : ℝ) (by norm_num) hl hh
    (cp781.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound22 (n : ℕ) (hl : 6009 ≤ n) (hh : n ≤ 6037) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 1 3
  norm_num at hs
  have ht := log_lower (x := (6009:ℝ)) (b := 6000) (by norm_num) (by norm_num)
  have hq : (174150787653199 / 20015000000000 : ℝ) ≤ Real.log (6009:ℝ) := by linarith
  exact interval 6009 6037 784 n (174150787653199 / 20015000000000 : ℝ) (by norm_num) hl hh
    (cp784.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound23 (n : ℕ) (hl : 6038 ≤ n) (hh : n ≤ 6064) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 1 3
  norm_num at hs
  have ht := log_lower (x := (6038:ℝ)) (b := 6000) (by norm_num) (by norm_num)
  have hq : (262001896298927 / 30095000000000 : ℝ) ≤ Real.log (6038:ℝ) := by linarith
  exact interval 6038 6064 787 n (262001896298927 / 30095000000000 : ℝ) (by norm_num) hl hh
    (cp787.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound24 (n : ℕ) (hl : 6065 ≤ n) (hh : n ≤ 6091) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 1 3
  norm_num at hs
  have ht := log_lower (x := (6065:ℝ)) (b := 6000) (by norm_num) (by norm_num)
  have hq : (105089645417729 / 12065000000000 : ℝ) ≤ Real.log (6065:ℝ) := by linarith
  exact interval 6065 6091 790 n (105089645417729 / 12065000000000 : ℝ) (by norm_num) hl hh
    (cp790.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound25 (n : ℕ) (hl : 6092 ≤ n) (hh : n ≤ 6133) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 5 2
  norm_num at hs
  have ht := log_lower (x := (6092:ℝ)) (b := 6075) (by norm_num) (by norm_num)
  have hq : (1060321407288057 / 121670000000000 : ℝ) ≤ Real.log (6092:ℝ) := by linarith
  exact interval 6092 6133 795 n (1060321407288057 / 121670000000000 : ℝ) (by norm_num) hl hh
    (cp795.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound26 (n : ℕ) (hl : 6134 ≤ n) (hh : n ≤ 6177) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 5 2
  norm_num at hs
  have ht := log_lower (x := (6134:ℝ)) (b := 6075) (by norm_num) (by norm_num)
  have hq : (1064820420940239 / 122090000000000 : ℝ) ≤ Real.log (6134:ℝ) := by linarith
  exact interval 6134 6177 800 n (1064820420940239 / 122090000000000 : ℝ) (by norm_num) hl hh
    (cp800.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound27 (n : ℕ) (hl : 6178 ≤ n) (hh : n ≤ 6213) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 1 0
  norm_num at hs
  have ht := log_lower (x := (6178:ℝ)) (b := 6144) (by norm_num) (by norm_num)
  have hq : (268889139327799 / 30805000000000 : ℝ) ≤ Real.log (6178:ℝ) := by linarith
  exact interval 6178 6213 804 n (268889139327799 / 30805000000000 : ℝ) (by norm_num) hl hh
    (cp804.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound28 (n : ℕ) (hl : 6214 ≤ n) (hh : n ≤ 6249) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 1 0
  norm_num at hs
  have ht := log_lower (x := (6214:ℝ)) (b := 6144) (by norm_num) (by norm_num)
  have hq : (269854230142261 / 30895000000000 : ℝ) ≤ Real.log (6214:ℝ) := by linarith
  exact interval 6214 6249 808 n (269854230142261 / 30895000000000 : ℝ) (by norm_num) hl hh
    (cp808.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound29 (n : ℕ) (hl : 6250 ≤ n) (hh : n ≤ 6285) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 5
  norm_num at hs
  have ht := log_lower (x := (6250:ℝ)) (b := 6250) (by norm_num) (by norm_num)
  have hq : (43701683709 / 5000000000 : ℝ) ≤ Real.log (6250:ℝ) := by linarith
  exact interval 6250 6285 812 n (43701683709 / 5000000000 : ℝ) (by norm_num) hl hh
    (cp812.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound30 (n : ℕ) (hl : 6286 ≤ n) (hh : n ≤ 6328) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 5
  norm_num at hs
  have ht := log_lower (x := (6286:ℝ)) (b := 6250) (by norm_num) (by norm_num)
  have hq : (68525538372003 / 7835000000000 : ℝ) ≤ Real.log (6286:ℝ) := by linarith
  exact interval 6286 6328 817 n (68525538372003 / 7835000000000 : ℝ) (by norm_num) hl hh
    (cp817.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound31 (n : ℕ) (hl : 6329 ≤ n) (hh : n ≤ 6388) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 5
  norm_num at hs
  have ht := log_lower (x := (6329:ℝ)) (b := 6250) (by norm_num) (by norm_num)
  have hq : (550513479375511 / 62895000000000 : ℝ) ≤ Real.log (6329:ℝ) := by linarith
  exact interval 6329 6388 824 n (550513479375511 / 62895000000000 : ℝ) (by norm_num) hl hh
    (cp824.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound32 (n : ℕ) (hl : 6389 ≤ n) (hh : n ≤ 6466) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 5
  norm_num at hs
  have ht := log_lower (x := (6389:ℝ)) (b := 6250) (by norm_num) (by norm_num)
  have hq : (553735580398051 / 63195000000000 : ℝ) ≤ Real.log (6389:ℝ) := by linarith
  exact interval 6389 6466 833 n (553735580398051 / 63195000000000 : ℝ) (by norm_num) hl hh
    (cp833.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound33 (n : ℕ) (hl : 6467 ≤ n) (hh : n ≤ 6515) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 0 2
  norm_num at hs
  have ht := log_lower (x := (6467:ℝ)) (b := 6400) (by norm_num) (by norm_num)
  have hq : (112901073386489 / 12867000000000 : ℝ) ≤ Real.log (6467:ℝ) := by linarith
  exact interval 6467 6515 838 n (112901073386489 / 12867000000000 : ℝ) (by norm_num) hl hh
    (cp838.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound34 (n : ℕ) (hl : 6516 ≤ n) (hh : n ≤ 6552) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 4 1
  norm_num at hs
  have ht := log_lower (x := (6516:ℝ)) (b := 6480) (by norm_num) (by norm_num)
  have hq : (253624620743 / 28880000000 : ℝ) ≤ Real.log (6516:ℝ) := by linarith
  exact interval 6516 6552 842 n (253624620743 / 28880000000 : ℝ) (by norm_num) hl hh
    (cp842.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound35 (n : ℕ) (hl : 6553 ≤ n) (hh : n ≤ 6596) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 4 1
  norm_num at hs
  have ht := log_lower (x := (6553:ℝ)) (b := 6480) (by norm_num) (by norm_num)
  have hq : (9162384715079 / 1042640000000 : ℝ) ≤ Real.log (6553:ℝ) := by linarith
  exact interval 6553 6596 847 n (9162384715079 / 1042640000000 : ℝ) (by norm_num) hl hh
    (cp847.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound36 (n : ℕ) (hl : 6597 ≤ n) (hh : n ≤ 6640) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 0
  norm_num at hs
  have ht := log_lower (x := (6597:ℝ)) (b := 6561) (by norm_num) (by norm_num)
  have hq : (1607171165787 / 182750000000 : ℝ) ≤ Real.log (6597:ℝ) := by linarith
  exact interval 6597 6640 852 n (1607171165787 / 182750000000 : ℝ) (by norm_num) hl hh
    (cp852.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound37 (n : ℕ) (hl : 6641 ≤ n) (hh : n ≤ 6677) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 0
  norm_num at hs
  have ht := log_lower (x := (6641:ℝ)) (b := 6561) (by norm_num) (by norm_num)
  have hq : (14523879432777 / 1650250000000 : ℝ) ≤ Real.log (6641:ℝ) := by linarith
  exact interval 6641 6677 856 n (14523879432777 / 1650250000000 : ℝ) (by norm_num) hl hh
    (cp856.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound38 (n : ℕ) (hl : 6678 ≤ n) (hh : n ≤ 6713) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 0
  norm_num at hs
  have ht := log_lower (x := (6678:ℝ)) (b := 6561) (by norm_num) (by norm_num)
  have hq : (3238617352767 / 367750000000 : ℝ) ≤ Real.log (6678:ℝ) := by linarith
  exact interval 6678 6713 860 n (3238617352767 / 367750000000 : ℝ) (by norm_num) hl hh
    (cp860.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound39 (n : ℕ) (hl : 6714 ≤ n) (hh : n ≤ 6765) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 0
  norm_num at hs
  have ht := log_lower (x := (6714:ℝ)) (b := 6561) (by norm_num) (by norm_num)
  have hq : (129976250043 / 14750000000 : ℝ) ≤ Real.log (6714:ℝ) := by linarith
  exact interval 6714 6765 866 n (129976250043 / 14750000000 : ℝ) (by norm_num) hl hh
    (cp866.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound40 (n : ℕ) (hl : 6766 ≤ n) (hh : n ≤ 6810) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 3
  norm_num at hs
  have ht := log_lower (x := (6766:ℝ)) (b := 6750) (by norm_num) (by norm_num)
  have hq : (298016492077433 / 33790000000000 : ℝ) ≤ Real.log (6766:ℝ) := by linarith
  exact interval 6766 6810 871 n (298016492077433 / 33790000000000 : ℝ) (by norm_num) hl hh
    (cp871.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound41 (n : ℕ) (hl : 6811 ≤ n) (hh : n ≤ 6855) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 3
  norm_num at hs
  have ht := log_lower (x := (6811:ℝ)) (b := 6750) (by norm_num) (by norm_num)
  have hq : (1196933752311947 / 135610000000000 : ℝ) ≤ Real.log (6811:ℝ) := by linarith
  exact interval 6811 6855 876 n (1196933752311947 / 135610000000000 : ℝ) (by norm_num) hl hh
    (cp876.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound42 (n : ℕ) (hl : 6856 ≤ n) (hh : n ≤ 6900) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 3
  norm_num at hs
  have ht := log_lower (x := (6856:ℝ)) (b := 6750) (by norm_num) (by norm_num)
  have hq : (600900768157081 / 68030000000000 : ℝ) ≤ Real.log (6856:ℝ) := by linarith
  exact interval 6856 6900 881 n (600900768157081 / 68030000000000 : ℝ) (by norm_num) hl hh
    (cp881.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound43 (n : ℕ) (hl : 6901 ≤ n) (hh : n ≤ 6953) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 3
  norm_num at hs
  have ht := log_lower (x := (6901:ℝ)) (b := 6750) (by norm_num) (by norm_num)
  have hq : (1206669320316377 / 136510000000000 : ℝ) ≤ Real.log (6901:ℝ) := by linarith
  exact interval 6901 6953 887 n (1206669320316377 / 136510000000000 : ℝ) (by norm_num) hl hh
    (cp887.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound44 (n : ℕ) (hl : 6954 ≤ n) (hh : n ≤ 6999) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 0
  norm_num at hs
  have ht := log_lower (x := (6954:ℝ)) (b := 6912) (by norm_num) (by norm_num)
  have hq : (204455840655569 / 23110000000000 : ℝ) ≤ Real.log (6954:ℝ) := by linarith
  exact interval 6954 6999 892 n (204455840655569 / 23110000000000 : ℝ) (by norm_num) hl hh
    (cp892.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound45 (n : ℕ) (hl : 7000 ≤ n) (hh : n ≤ 7068) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 0
  norm_num at hs
  have ht := log_lower (x := (7000:ℝ)) (b := 6912) (by norm_num) (by norm_num)
  have hq : (153965238814381 / 17390000000000 : ℝ) ≤ Real.log (7000:ℝ) := by linarith
  exact interval 7000 7068 900 n (153965238814381 / 17390000000000 : ℝ) (by norm_num) hl hh
    (cp900.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound46 (n : ℕ) (hl : 7069 ≤ n) (hh : n ≤ 7140) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 0
  norm_num at hs
  have ht := log_lower (x := (7069:ℝ)) (b := 6912) (by norm_num) (by norm_num)
  have hq : (1239202210387499 / 139810000000000 : ℝ) ≤ Real.log (7069:ℝ) := by linarith
  exact interval 7069 7140 908 n (1239202210387499 / 139810000000000 : ℝ) (by norm_num) hl hh
    (cp908.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound47 (n : ℕ) (hl : 7141 ≤ n) (hh : n ≤ 7196) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 0
  norm_num at hs
  have ht := log_lower (x := (7141:ℝ)) (b := 6912) (by norm_num) (by norm_num)
  have hq : (1247007740689187 / 140530000000000 : ℝ) ≤ Real.log (7141:ℝ) := by linarith
  exact interval 7141 7196 914 n (1247007740689187 / 140530000000000 : ℝ) (by norm_num) hl hh
    (cp914.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound48 (n : ℕ) (hl : 7197 ≤ n) (hh : n ≤ 7243) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 0
  norm_num at hs
  have ht := log_lower (x := (7197:ℝ)) (b := 6912) (by norm_num) (by norm_num)
  have hq : (417692902900537 / 47030000000000 : ℝ) ≤ Real.log (7197:ℝ) := by linarith
  exact interval 7197 7243 919 n (417692902900537 / 47030000000000 : ℝ) (by norm_num) hl hh
    (cp919.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound49 (n : ℕ) (hl : 7244 ≤ n) (hh : n ≤ 7304) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 2 2
  norm_num at hs
  have ht := log_lower (x := (7244:ℝ)) (b := 7200) (by norm_num) (by norm_num)
  have hq : (320943108904941 / 36110000000000 : ℝ) ≤ Real.log (7244:ℝ) := by linarith
  exact interval 7244 7304 926 n (320943108904941 / 36110000000000 : ℝ) (by norm_num) hl hh
    (cp926.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound50 (n : ℕ) (hl : 7305 ≤ n) (hh : n ≤ 7343) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7305:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (21640284588407 / 2432500000000 : ℝ) ≤ Real.log (7305:ℝ) := by linarith
  exact interval 7305 7343 930 n (21640284588407 / 2432500000000 : ℝ) (by norm_num) hl hh
    (cp930.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound51 (n : ℕ) (hl : 7344 ≤ n) (hh : n ≤ 7388) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7344:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (6030860352989 / 677500000000 : ℝ) ≤ Real.log (7344:ℝ) := by linarith
  exact interval 7344 7388 935 n (6030860352989 / 677500000000 : ℝ) (by norm_num) hl hh
    (cp935.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound52 (n : ℕ) (hl : 7389 ≤ n) (hh : n ≤ 7417) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7389:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (36321340353229 / 4077500000000 : ℝ) ≤ Real.log (7389:ℝ) := by linarith
  exact interval 7389 7417 938 n (36321340353229 / 4077500000000 : ℝ) (by norm_num) hl hh
    (cp938.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound53 (n : ℕ) (hl : 7418 ≤ n) (hh : n ≤ 7444) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7418:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (81920474235943 / 9192500000000 : ℝ) ≤ Real.log (7418:ℝ) := by linarith
  exact interval 7418 7444 941 n (81920474235943 / 9192500000000 : ℝ) (by norm_num) hl hh
    (cp941.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound54 (n : ℕ) (hl : 7445 ≤ n) (hh : n ≤ 7456) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7445:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (65683451882873 / 7367500000000 : ℝ) ≤ Real.log (7445:ℝ) := by linarith
  exact interval 7445 7456 942 n (65683451882873 / 7367500000000 : ℝ) (by norm_num) hl hh
    (cp942.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound55 (n : ℕ) (hl : 7457 ≤ n) (hh : n ≤ 7473) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7457:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (328744087179073 / 36867500000000 : ℝ) ≤ Real.log (7457:ℝ) := by linarith
  exact interval 7457 7473 944 n (328744087179073 / 36867500000000 : ℝ) (by norm_num) hl hh
    (cp944.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound56 (n : ℕ) (hl : 7474 ≤ n) (hh : n ≤ 7483) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7474:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (82301773294769 / 9227500000000 : ℝ) ≤ Real.log (7474:ℝ) := by linarith
  exact interval 7474 7483 945 n (82301773294769 / 9227500000000 : ℝ) (by norm_num) hl hh
    (cp945.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound57 (n : ℕ) (hl : 7484 ≤ n) (hh : n ≤ 7500) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 1
  norm_num at hs
  have ht := log_lower (x := (7484:ℝ)) (b := 7290) (by norm_num) (by norm_num)
  have hq : (164739724824833 / 18467500000000 : ℝ) ≤ Real.log (7484:ℝ) := by linarith
  exact interval 7484 7500 947 n (164739724824833 / 18467500000000 : ℝ) (by norm_num) hl hh
    (cp947.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound58 (n : ℕ) (hl : 7501 ≤ n) (hh : n ≤ 7526) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 4
  norm_num at hs
  have ht := log_lower (x := (7501:ℝ)) (b := 7500) (by norm_num) (by norm_num)
  have hq : (1338507971327983 / 150010000000000 : ℝ) ≤ Real.log (7501:ℝ) := by linarith
  exact interval 7501 7526 950 n (1338507971327983 / 150010000000000 : ℝ) (by norm_num) hl hh
    (cp950.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound59 (n : ℕ) (hl : 7527 ≤ n) (hh : n ≤ 7553) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 4
  norm_num at hs
  have ht := log_lower (x := (7527:ℝ)) (b := 7500) (by norm_num) (by norm_num)
  have hq : (447115954161847 / 50090000000000 : ℝ) ≤ Real.log (7527:ℝ) := by linarith
  exact interval 7527 7553 953 n (447115954161847 / 50090000000000 : ℝ) (by norm_num) hl hh
    (cp953.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound60 (n : ℕ) (hl : 7554 ≤ n) (hh : n ≤ 7596) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 4
  norm_num at hs
  have ht := log_lower (x := (7554:ℝ)) (b := 7500) (by norm_num) (by norm_num)
  have hq : (224049496704347 / 25090000000000 : ℝ) ≤ Real.log (7554:ℝ) := by linarith
  exact interval 7554 7596 958 n (224049496704347 / 25090000000000 : ℝ) (by norm_num) hl hh
    (cp958.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound61 (n : ℕ) (hl : 7597 ≤ n) (hh : n ≤ 7657) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 4
  norm_num at hs
  have ht := log_lower (x := (7597:ℝ)) (b := 7500) (by norm_num) (by norm_num)
  have hq : (1348993723294351 / 150970000000000 : ℝ) ≤ Real.log (7597:ℝ) := by linarith
  exact interval 7597 7657 965 n (1348993723294351 / 150970000000000 : ℝ) (by norm_num) hl hh
    (cp965.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound62 (n : ℕ) (hl : 7658 ≤ n) (hh : n ≤ 7713) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 4
  norm_num at hs
  have ht := log_lower (x := (7658:ℝ)) (b := 7500) (by norm_num) (by norm_num)
  have hq : (677828272428157 / 75790000000000 : ℝ) ≤ Real.log (7658:ℝ) := by linarith
  exact interval 7658 7713 971 n (677828272428157 / 75790000000000 : ℝ) (by norm_num) hl hh
    (cp971.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound63 (n : ℕ) (hl : 7714 ≤ n) (hh : n ≤ 7775) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 1 1
  norm_num at hs
  have ht := log_lower (x := (7714:ℝ)) (b := 7680) (by norm_num) (by norm_num)
  have hq : (137788494032959 / 15394000000000 : ℝ) ≤ Real.log (7714:ℝ) := by linarith
  exact interval 7714 7775 978 n (137788494032959 / 15394000000000 : ℝ) (by norm_num) hl hh
    (cp978.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound64 (n : ℕ) (hl : 7776 ≤ n) (hh : n ≤ 7839) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 5 0
  norm_num at hs
  have ht := log_lower (x := (7776:ℝ)) (b := 7776) (by norm_num) (by norm_num)
  have hq : (279962417 / 31250000 : ℝ) ≤ Real.log (7776:ℝ) := by linarith
  exact interval 7776 7839 985 n (279962417 / 31250000 : ℝ) (by norm_num) hl hh
    (cp985.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound65 (n : ℕ) (hl : 7840 ≤ n) (hh : n ≤ 7887) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 5 0
  norm_num at hs
  have ht := log_lower (x := (7840:ℝ)) (b := 7776) (by norm_num) (by norm_num)
  have hq : (17093332437 / 1906250000 : ℝ) ≤ Real.log (7840:ℝ) := by linarith
  exact interval 7840 7887 990 n (17093332437 / 1906250000 : ℝ) (by norm_num) hl hh
    (cp990.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound66 (n : ℕ) (hl : 7888 ≤ n) (hh : n ≤ 7949) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 5 0
  norm_num at hs
  have ht := log_lower (x := (7888:ℝ)) (b := 7776) (by norm_num) (by norm_num)
  have hq : (274520706243 / 30593750000 : ℝ) ≤ Real.log (7888:ℝ) := by linarith
  exact interval 7888 7949 997 n (274520706243 / 30593750000 : ℝ) (by norm_num) hl hh
    (cp997.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound67 (n : ℕ) (hl : 7950 ≤ n) (hh : n ≤ 8012) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 5 0
  norm_num at hs
  have ht := log_lower (x := (7950:ℝ)) (b := 7776) (by norm_num) (by norm_num)
  have hq : (735593994957 / 81906250000 : ℝ) ≤ Real.log (7950:ℝ) := by linarith
  exact interval 7950 8012 1004 n (735593994957 / 81906250000 : ℝ) (by norm_num) hl hh
    (cp1004.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound68 (n : ℕ) (hl : 8013 ≤ n) (hh : n ≤ 8060) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 0 3
  norm_num at hs
  have ht := log_lower (x := (8013:ℝ)) (b := 8000) (by norm_num) (by norm_num)
  have hq : (1439379826578431 / 160130000000000 : ℝ) ≤ Real.log (8013:ℝ) := by linarith
  exact interval 8013 8060 1009 n (1439379826578431 / 160130000000000 : ℝ) (by norm_num) hl hh
    (cp1009.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound69 (n : ℕ) (hl : 8061 ≤ n) (hh : n ≤ 8098) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 0 3
  norm_num at hs
  have ht := log_lower (x := (8061:ℝ)) (b := 8000) (by norm_num) (by norm_num)
  have hq : (1444653681051407 / 160610000000000 : ℝ) ≤ Real.log (8061:ℝ) := by linarith
  exact interval 8061 8098 1013 n (1444653681051407 / 160610000000000 : ℝ) (by norm_num) hl hh
    (cp1013.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound70 (n : ℕ) (hl : 8099 ≤ n) (hh : n ≤ 8143) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 0 3
  norm_num at hs
  have ht := log_lower (x := (8099:ℝ)) (b := 8000) (by norm_num) (by norm_num)
  have hq : (1448828815842513 / 160990000000000 : ℝ) ≤ Real.log (8099:ℝ) := by linarith
  exact interval 8099 8143 1018 n (1448828815842513 / 160990000000000 : ℝ) (by norm_num) hl hh
    (cp1018.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound71 (n : ℕ) (hl : 8144 ≤ n) (hh : n ≤ 8181) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 4 2
  norm_num at hs
  have ht := log_lower (x := (8144:ℝ)) (b := 8100) (by norm_num) (by norm_num)
  have hq : (22855908835307 / 2538125000000 : ℝ) ≤ Real.log (8144:ℝ) := by linarith
  exact interval 8144 8181 1022 n (22855908835307 / 2538125000000 : ℝ) (by norm_num) hl hh
    (cp1022.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound72 (n : ℕ) (hl : 8182 ≤ n) (hh : n ≤ 8225) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 4 2
  norm_num at hs
  have ht := log_lower (x := (8182:ℝ)) (b := 8100) (by norm_num) (by norm_num)
  have hq : (45842438150267 / 5088125000000 : ℝ) ≤ Real.log (8182:ℝ) := by linarith
  exact interval 8182 8225 1027 n (45842438150267 / 5088125000000 : ℝ) (by norm_num) hl hh
    (cp1027.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound73 (n : ℕ) (hl : 8226 ≤ n) (hh : n ≤ 8263) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8226:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (740045876400751 / 82090000000000 : ℝ) ≤ Real.log (8226:ℝ) := by linarith
  exact interval 8226 8263 1031 n (740045876400751 / 82090000000000 : ℝ) (by norm_num) hl hh
    (cp1031.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound74 (n : ℕ) (hl : 8264 ≤ n) (hh : n ≤ 8308) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8264:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (185534487484023 / 20570000000000 : ℝ) ≤ Real.log (8264:ℝ) := by linarith
  exact interval 8264 8308 1036 n (185534487484023 / 20570000000000 : ℝ) (by norm_num) hl hh
    (cp1036.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound75 (n : ℕ) (hl : 8309 ≤ n) (hh : n ≤ 8362) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8309:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1489230810876939 / 165010000000000 : ℝ) ≤ Real.log (8309:ℝ) := by linarith
  exact interval 8309 8362 1042 n (1489230810876939 / 165010000000000 : ℝ) (by norm_num) hl hh
    (cp1042.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound76 (n : ℕ) (hl : 8363 ≤ n) (hh : n ≤ 8409) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8363:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (299035340816529 / 33110000000000 : ℝ) ≤ Real.log (8363:ℝ) := by linarith
  exact interval 8363 8409 1047 n (299035340816529 / 33110000000000 : ℝ) (by norm_num) hl hh
    (cp1047.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound77 (n : ℕ) (hl : 8410 ≤ n) (hh : n ≤ 8447) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8410:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (750175916677139 / 83010000000000 : ℝ) ≤ Real.log (8410:ℝ) := by linarith
  exact interval 8410 8447 1051 n (750175916677139 / 83010000000000 : ℝ) (by norm_num) hl hh
    (cp1051.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound78 (n : ℕ) (hl : 8448 ≤ n) (hh : n ≤ 8500) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8448:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1175418734707 / 130000000000 : ℝ) ≤ Real.log (8448:ℝ) := by linarith
  exact interval 8448 8500 1057 n (1175418734707 / 130000000000 : ℝ) (by norm_num) hl hh
    (cp1057.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound79 (n : ℕ) (hl : 8501 ≤ n) (hh : n ≤ 8530) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8501:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1510371764497227 / 166930000000000 : ℝ) ≤ Real.log (8501:ℝ) := by linarith
  exact interval 8501 8530 1060 n (1510371764497227 / 166930000000000 : ℝ) (by norm_num) hl hh
    (cp1060.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound80 (n : ℕ) (hl : 8531 ≤ n) (hh : n ≤ 8558) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8531:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1513675038500397 / 167230000000000 : ℝ) ≤ Real.log (8531:ℝ) := by linarith
  exact interval 8531 8558 1063 n (1513675038500397 / 167230000000000 : ℝ) (by norm_num) hl hh
    (cp1063.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound81 (n : ℕ) (hl : 8559 ≤ n) (hh : n ≤ 8586) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8559:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1516758094236689 / 167510000000000 : ℝ) ≤ Real.log (8559:ℝ) := by linarith
  exact interval 8559 8586 1066 n (1516758094236689 / 167510000000000 : ℝ) (by norm_num) hl hh
    (cp1066.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound82 (n : ℕ) (hl : 8587 ≤ n) (hh : n ≤ 8613) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8587:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (1519841149972981 / 167790000000000 : ℝ) ≤ Real.log (8587:ℝ) := by linarith
  exact interval 8587 8613 1069 n (1519841149972981 / 167790000000000 : ℝ) (by norm_num) hl hh
    (cp1069.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound83 (n : ℕ) (hl : 8614 ≤ n) (hh : n ≤ 8641) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 0
  norm_num at hs
  have ht := log_lower (x := (8614:ℝ)) (b := 8192) (by norm_num) (by norm_num)
  have hq : (761407048287917 / 84030000000000 : ℝ) ≤ Real.log (8614:ℝ) := by linarith
  exact interval 8614 8641 1072 n (761407048287917 / 84030000000000 : ℝ) (by norm_num) hl hh
    (cp1072.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound84 (n : ℕ) (hl : 8642 ≤ n) (hh : n ≤ 8677) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 3 1
  norm_num at hs
  have ht := log_lower (x := (8642:ℝ)) (b := 8640) (by norm_num) (by norm_num)
  have hq : (195813470162009 / 21602500000000 : ℝ) ≤ Real.log (8642:ℝ) := by linarith
  exact interval 8642 8677 1076 n (195813470162009 / 21602500000000 : ℝ) (by norm_num) hl hh
    (cp1076.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound85 (n : ℕ) (hl : 8678 ≤ n) (hh : n ≤ 8714) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 3 1
  norm_num at hs
  have ht := log_lower (x := (8678:ℝ)) (b := 8640) (by norm_num) (by norm_num)
  have hq : (196311357265691 / 21647500000000 : ℝ) ≤ Real.log (8678:ℝ) := by linarith
  exact interval 8678 8714 1080 n (196311357265691 / 21647500000000 : ℝ) (by norm_num) hl hh
    (cp1080.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound86 (n : ℕ) (hl : 8715 ≤ n) (hh : n ≤ 8767) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 3 1
  norm_num at hs
  have ht := log_lower (x := (8715:ℝ)) (b := 8640) (by norm_num) (by norm_num)
  have hq : (26243076608893 / 2892500000000 : ℝ) ≤ Real.log (8715:ℝ) := by linarith
  exact interval 8715 8767 1086 n (26243076608893 / 2892500000000 : ℝ) (by norm_num) hl hh
    (cp1086.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound87 (n : ℕ) (hl : 8768 ≤ n) (hh : n ≤ 8830) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 0
  norm_num at hs
  have ht := log_lower (x := (8768:ℝ)) (b := 8748) (by norm_num) (by norm_num)
  have hq : (397563454844579 / 43790000000000 : ℝ) ≤ Real.log (8768:ℝ) := by linarith
  exact interval 8768 8830 1093 n (397563454844579 / 43790000000000 : ℝ) (by norm_num) hl hh
    (cp1093.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound88 (n : ℕ) (hl : 8831 ≤ n) (hh : n ≤ 8894) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 0
  norm_num at hs
  have ht := log_lower (x := (8831:ℝ)) (b := 8748) (by norm_num) (by norm_num)
  have hq : (1597232065017779 / 175790000000000 : ℝ) ≤ Real.log (8831:ℝ) := by linarith
  exact interval 8831 8894 1100 n (1597232065017779 / 175790000000000 : ℝ) (by norm_num) hl hh
    (cp1100.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound89 (n : ℕ) (hl : 8895 ≤ n) (hh : n ≤ 8967) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 0
  norm_num at hs
  have ht := log_lower (x := (8895:ℝ)) (b := 8748) (by norm_num) (by norm_num)
  have hq : (534773692153681 / 58810000000000 : ℝ) ≤ Real.log (8895:ℝ) := by linarith
  exact interval 8895 8967 1108 n (534773692153681 / 58810000000000 : ℝ) (by norm_num) hl hh
    (cp1108.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound90 (n : ℕ) (hl : 8968 ≤ n) (hh : n ≤ 9024) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 0
  norm_num at hs
  have ht := log_lower (x := (8968:ℝ)) (b := 8748) (by norm_num) (by norm_num)
  have hq : (403101745034629 / 44290000000000 : ℝ) ≤ Real.log (8968:ℝ) := by linarith
  exact interval 8968 9024 1114 n (403101745034629 / 44290000000000 : ℝ) (by norm_num) hl hh
    (cp1114.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound91 (n : ℕ) (hl : 9025 ≤ n) (hh : n ≤ 9088) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 3
  norm_num at hs
  have ht := log_lower (x := (9025:ℝ)) (b := 9000) (by norm_num) (by norm_num)
  have hq : (16416726188277 / 1802500000000 : ℝ) ≤ Real.log (9025:ℝ) := by linarith
  exact interval 9025 9088 1121 n (16416726188277 / 1802500000000 : ℝ) (by norm_num) hl hh
    (cp1121.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound92 (n : ℕ) (hl : 9089 ≤ n) (hh : n ≤ 9145) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 3
  norm_num at hs
  have ht := log_lower (x := (9089:ℝ)) (b := 9000) (by norm_num) (by norm_num)
  have hq : (412194951483693 / 45222500000000 : ℝ) ≤ Real.log (9089:ℝ) := by linarith
  exact interval 9089 9145 1127 n (412194951483693 / 45222500000000 : ℝ) (by norm_num) hl hh
    (cp1127.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound93 (n : ℕ) (hl : 9146 ≤ n) (hh : n ≤ 9201) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 3
  norm_num at hs
  have ht := log_lower (x := (9146:ℝ)) (b := 9000) (by norm_num) (by norm_num)
  have hq : (206888705556501 / 22682500000000 : ℝ) ≤ Real.log (9146:ℝ) := by linarith
  exact interval 9146 9201 1133 n (206888705556501 / 22682500000000 : ℝ) (by norm_num) hl hh
    (cp1133.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound94 (n : ℕ) (hl : 9202 ≤ n) (hh : n ≤ 9264) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 3
  norm_num at hs
  have ht := log_lower (x := (9202:ℝ)) (b := 9000) (by norm_num) (by norm_num)
  have hq : (207666054146337 / 22752500000000 : ℝ) ≤ Real.log (9202:ℝ) := by linarith
  exact interval 9202 9264 1140 n (207666054146337 / 22752500000000 : ℝ) (by norm_num) hl hh
    (cp1140.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound95 (n : ℕ) (hl : 9265 ≤ n) (hh : n ≤ 9329) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 2 0
  norm_num at hs
  have ht := log_lower (x := (9265:ℝ)) (b := 9216) (by norm_num) (by norm_num)
  have hq : (8440271889939 / 924050000000 : ℝ) ≤ Real.log (9265:ℝ) := by linarith
  exact interval 9265 9329 1147 n (8440271889939 / 924050000000 : ℝ) (by norm_num) hl hh
    (cp1147.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound96 (n : ℕ) (hl : 9330 ≤ n) (hh : n ≤ 9394) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 2 0
  norm_num at hs
  have ht := log_lower (x := (9330:ℝ)) (b := 9216) (by norm_num) (by norm_num)
  have hq : (1412740025529 / 154550000000 : ℝ) ≤ Real.log (9330:ℝ) := by linarith
  exact interval 9330 9394 1154 n (1412740025529 / 154550000000 : ℝ) (by norm_num) hl hh
    (cp1154.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound97 (n : ℕ) (hl : 9395 ≤ n) (hh : n ≤ 9459) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 5
  norm_num at hs
  have ht := log_lower (x := (9395:ℝ)) (b := 9375) (by norm_num) (by norm_num)
  have hq : (343413401449 / 37540000000 : ℝ) ≤ Real.log (9395:ℝ) := by linarith
  exact interval 9395 9459 1161 n (343413401449 / 37540000000 : ℝ) (by norm_num) hl hh
    (cp1161.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound98 (n : ℕ) (hl : 9460 ≤ n) (hh : n ≤ 9541) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 5
  norm_num at hs
  have ht := log_lower (x := (9460:ℝ)) (b := 9375) (by norm_num) (by norm_num)
  have hq : (689724711379 / 75340000000 : ℝ) ≤ Real.log (9460:ℝ) := by linarith
  exact interval 9460 9541 1170 n (689724711379 / 75340000000 : ℝ) (by norm_num) hl hh
    (cp1170.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound99 (n : ℕ) (hl : 9542 ≤ n) (hh : n ≤ 9641) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 5
  norm_num at hs
  have ht := log_lower (x := (9542:ℝ)) (b := 9375) (by norm_num) (by norm_num)
  have hq : (3466902671929 / 378340000000 : ℝ) ≤ Real.log (9542:ℝ) := by linarith
  exact interval 9542 9641 1181 n (3466902671929 / 378340000000 : ℝ) (by norm_num) hl hh
    (cp1181.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound100 (n : ℕ) (hl : 9642 ≤ n) (hh : n ≤ 9726) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 1 2
  norm_num at hs
  have ht := log_lower (x := (9642:ℝ)) (b := 9600) (by norm_num) (by norm_num)
  have hq : (36775806786583 / 4008750000000 : ℝ) ≤ Real.log (9642:ℝ) := by linarith
  exact interval 9642 9726 1190 n (36775806786583 / 4008750000000 : ℝ) (by norm_num) hl hh
    (cp1190.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound101 (n : ℕ) (hl : 9727 ≤ n) (hh : n ≤ 9811) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 5 1
  norm_num at hs
  have ht := log_lower (x := (9727:ℝ)) (b := 9720) (by norm_num) (by norm_num)
  have hq : (1785752045986779 / 194470000000000 : ℝ) ≤ Real.log (9727:ℝ) := by linarith
  exact interval 9727 9811 1199 n (1785752045986779 / 194470000000000 : ℝ) (by norm_num) hl hh
    (cp1199.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound102 (n : ℕ) (hl : 9812 ≤ n) (hh : n ≤ 9911) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 5 1
  norm_num at hs
  have ht := log_lower (x := (9812:ℝ)) (b := 9720) (by norm_num) (by norm_num)
  have hq : (448814173937031 / 48830000000000 : ℝ) ≤ Real.log (9812:ℝ) := by linarith
  exact interval 9812 9911 1210 n (448814173937031 / 48830000000000 : ℝ) (by norm_num) hl hh
    (cp1210.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound103 (n : ℕ) (hl : 9912 ≤ n) (hh : n ≤ 10022) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 5 1
  norm_num at hs
  have ht := log_lower (x := (9912:ℝ)) (b := 9720) (by norm_num) (by norm_num)
  have hq : (37634138263413 / 4090000000000 : ℝ) ≤ Real.log (9912:ℝ) := by linarith
  exact interval 9912 10022 1222 n (37634138263413 / 4090000000000 : ℝ) (by norm_num) hl hh
    (cp1222.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound104 (n : ℕ) (hl : 10023 ≤ n) (hh : n ≤ 10109) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 0 4
  norm_num at hs
  have ht := log_lower (x := (10023:ℝ)) (b := 10000) (by norm_num) (by norm_num)
  have hq : (230580806545649 / 25028750000000 : ℝ) ≤ Real.log (10023:ℝ) := by linarith
  exact interval 10023 10109 1231 n (230580806545649 / 25028750000000 : ℝ) (by norm_num) hl hh
    (cp1231.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound105 (n : ℕ) (hl : 10110 ≤ n) (hh : n ≤ 10202) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 0 4
  norm_num at hs
  have ht := log_lower (x := (10110:ℝ)) (b := 10000) (by norm_num) (by norm_num)
  have hq : (23179993106093 / 2513750000000 : ℝ) ≤ Real.log (10110:ℝ) := by linarith
  exact interval 10110 10202 1241 n (23179993106093 / 2513750000000 : ℝ) (by norm_num) hl hh
    (cp1241.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound106 (n : ℕ) (hl : 10203 ≤ n) (hh : n ≤ 10304) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 4 3
  norm_num at hs
  have ht := log_lower (x := (10203:ℝ)) (b := 10125) (by norm_num) (by norm_num)
  have hq : (78181801685923 / 8470000000000 : ℝ) ≤ Real.log (10203:ℝ) := by linarith
  exact interval 10203 10304 1252 n (78181801685923 / 8470000000000 : ℝ) (by norm_num) hl hh
    (cp1252.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound107 (n : ℕ) (hl : 10305 ≤ n) (hh : n ≤ 10415) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 0 1
  norm_num at hs
  have ht := log_lower (x := (10305:ℝ)) (b := 10240) (by norm_num) (by norm_num)
  have hq : (94921849460051 / 10272500000000 : ℝ) ≤ Real.log (10305:ℝ) := by linarith
  exact interval 10305 10415 1264 n (94921849460051 / 10272500000000 : ℝ) (by norm_num) hl hh
    (cp1264.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound108 (n : ℕ) (hl : 10416 ≤ n) (hh : n ≤ 10511) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 4 0
  norm_num at hs
  have ht := log_lower (x := (10416:ℝ)) (b := 10368) (by norm_num) (by norm_num)
  have hq : (40057255871713 / 4330000000000 : ℝ) ≤ Real.log (10416:ℝ) := by linarith
  exact interval 10416 10511 1274 n (40057255871713 / 4330000000000 : ℝ) (by norm_num) hl hh
    (cp1274.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound109 (n : ℕ) (hl : 10512 ≤ n) (hh : n ≤ 10614) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 4 0
  norm_num at hs
  have ht := log_lower (x := (10512:ℝ)) (b := 10368) (by norm_num) (by norm_num)
  have hq : (2685479030669 / 290000000000 : ℝ) ≤ Real.log (10512:ℝ) := by linarith
  exact interval 10512 10614 1285 n (2685479030669 / 290000000000 : ℝ) (by norm_num) hl hh
    (cp1285.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound110 (n : ℕ) (hl : 10615 ≤ n) (hh : n ≤ 10709) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 4 0
  norm_num at hs
  have ht := log_lower (x := (10615:ℝ)) (b := 10368) (by norm_num) (by norm_num)
  have hq : (1945128775880263 / 209830000000000 : ℝ) ≤ Real.log (10615:ℝ) := by linarith
  exact interval 10615 10709 1295 n (1945128775880263 / 209830000000000 : ℝ) (by norm_num) hl hh
    (cp1295.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound111 (n : ℕ) (hl : 10710 ≤ n) (hh : n ≤ 10804) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 4 0
  norm_num at hs
  have ht := log_lower (x := (10710:ℝ)) (b := 10368) (by norm_num) (by norm_num)
  have hq : (108656273962531 / 11710000000000 : ℝ) ≤ Real.log (10710:ℝ) := by linarith
  exact interval 10710 10804 1305 n (108656273962531 / 11710000000000 : ℝ) (by norm_num) hl hh
    (cp1305.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound112 (n : ℕ) (hl : 10805 ≤ n) (hh : n ≤ 10898) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 3 2
  norm_num at hs
  have ht := log_lower (x := (10805:ℝ)) (b := 10800) (by norm_num) (by norm_num)
  have hq : (401324293982273 / 43210000000000 : ℝ) ≤ Real.log (10805:ℝ) := by linarith
  exact interval 10805 10898 1315 n (401324293982273 / 43210000000000 : ℝ) (by norm_num) hl hh
    (cp1315.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound113 (n : ℕ) (hl : 10899 ≤ n) (hh : n ≤ 10992) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 3 2
  norm_num at hs
  have ht := log_lower (x := (10899:ℝ)) (b := 10800) (by norm_num) (by norm_num)
  have hq : (224136837026443 / 24110000000000 : ℝ) ≤ Real.log (10899:ℝ) := by linarith
  exact interval 10899 10992 1325 n (224136837026443 / 24110000000000 : ℝ) (by norm_num) hl hh
    (cp1325.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound114 (n : ℕ) (hl : 10993 ≤ n) (hh : n ≤ 11087) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 7 1
  norm_num at hs
  have ht := log_lower (x := (10993:ℝ)) (b := 10935) (by norm_num) (by norm_num)
  have hq : (127525216485319 / 13705000000000 : ℝ) ≤ Real.log (10993:ℝ) := by linarith
  exact interval 10993 11087 1335 n (127525216485319 / 13705000000000 : ℝ) (by norm_num) hl hh
    (cp1335.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound115 (n : ℕ) (hl : 11088 ≤ n) (hh : n ≤ 11173) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 7 1
  norm_num at hs
  have ht := log_lower (x := (11088:ℝ)) (b := 10935) (by norm_num) (by norm_num)
  have hq : (113952122305573 / 12235000000000 : ℝ) ≤ Real.log (11088:ℝ) := by linarith
  exact interval 11088 11173 1344 n (113952122305573 / 12235000000000 : ℝ) (by norm_num) hl hh
    (cp1344.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound116 (n : ℕ) (hl : 11174 ≤ n) (hh : n ≤ 11267) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 7 1
  norm_num at hs
  have ht := log_lower (x := (11174:ℝ)) (b := 10935) (by norm_num) (by norm_num)
  have hq : (1030427982040831 / 110545000000000 : ℝ) ≤ Real.log (11174:ℝ) := by linarith
  exact interval 11174 11267 1354 n (1030427982040831 / 110545000000000 : ℝ) (by norm_num) hl hh
    (cp1354.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound117 (n : ℕ) (hl : 11268 ≤ n) (hh : n ≤ 11345) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 4
  norm_num at hs
  have ht := log_lower (x := (11268:ℝ)) (b := 11250) (by norm_num) (by norm_num)
  have hq : (23342964763063 / 2502000000000 : ℝ) ≤ Real.log (11268:ℝ) := by linarith
  exact interval 11268 11345 1362 n (23342964763063 / 2502000000000 : ℝ) (by norm_num) hl hh
    (cp1362.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound118 (n : ℕ) (hl : 11346 ≤ n) (hh : n ≤ 11421) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 4
  norm_num at hs
  have ht := log_lower (x := (11346:ℝ)) (b := 11250) (by norm_num) (by norm_num)
  have hq : (35161712748879 / 3766000000000 : ℝ) ≤ Real.log (11346:ℝ) := by linarith
  exact interval 11346 11421 1370 n (35161712748879 / 3766000000000 : ℝ) (by norm_num) hl hh
    (cp1370.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound119 (n : ℕ) (hl : 11422 ≤ n) (hh : n ≤ 11488) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 4
  norm_num at hs
  have ht := log_lower (x := (11422:ℝ)) (b := 11250) (by norm_num) (by norm_num)
  have hq : (26478901734021 / 2834000000000 : ℝ) ≤ Real.log (11422:ℝ) := by linarith
  exact interval 11422 11488 1377 n (26478901734021 / 2834000000000 : ℝ) (by norm_num) hl hh
    (cp1377.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound120 (n : ℕ) (hl : 11489 ≤ n) (hh : n ≤ 11563) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 4
  norm_num at hs
  have ht := log_lower (x := (11489:ℝ)) (b := 11250) (by norm_num) (by norm_num)
  have hq : (425180396280807 / 45478000000000 : ℝ) ≤ Real.log (11489:ℝ) := by linarith
  exact interval 11489 11563 1385 n (425180396280807 / 45478000000000 : ℝ) (by norm_num) hl hh
    (cp1385.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound121 (n : ℕ) (hl : 11564 ≤ n) (hh : n ≤ 11631) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 2 1
  norm_num at hs
  have ht := log_lower (x := (11564:ℝ)) (b := 11520) (by norm_num) (by norm_num)
  have hq : (539914682458407 / 57710000000000 : ℝ) ≤ Real.log (11564:ℝ) := by linarith
  exact interval 11564 11631 1392 n (539914682458407 / 57710000000000 : ℝ) (by norm_num) hl hh
    (cp1392.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound122 (n : ℕ) (hl : 11632 ≤ n) (hh : n ≤ 11689) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 2 1
  norm_num at hs
  have ht := log_lower (x := (11632:ℝ)) (b := 11520) (by norm_num) (by norm_num)
  have hq : (135461123811699 / 14470000000000 : ℝ) ≤ Real.log (11632:ℝ) := by linarith
  exact interval 11632 11689 1398 n (135461123811699 / 14470000000000 : ℝ) (by norm_num) hl hh
    (cp1398.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound123 (n : ℕ) (hl : 11690 ≤ n) (hh : n ≤ 11738) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11690:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (546862463271697 / 58385000000000 : ℝ) ≤ Real.log (11690:ℝ) := by linarith
  exact interval 11690 11738 1403 n (546862463271697 / 58385000000000 : ℝ) (by norm_num) hl hh
    (cp1403.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound124 (n : ℕ) (hl : 11739 ≤ n) (hh : n ≤ 11785) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11739:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (365503056948061 / 39005000000000 : ℝ) ≤ Real.log (11739:ℝ) := by linarith
  exact interval 11739 11785 1408 n (365503056948061 / 39005000000000 : ℝ) (by norm_num) hl hh
    (cp1408.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound125 (n : ℕ) (hl : 11786 ≤ n) (hh : n ≤ 11825) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11786:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (21983595450409 / 2345000000000 : ℝ) ≤ Real.log (11786:ℝ) := by linarith
  exact interval 11786 11825 1412 n (21983595450409 / 2345000000000 : ℝ) (by norm_num) hl hh
    (cp1412.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound126 (n : ℕ) (hl : 11826 ≤ n) (hh : n ≤ 11871) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11826:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (1359818055569 / 145000000000 : ℝ) ≤ Real.log (11826:ℝ) := by linarith
  exact interval 11826 11871 1417 n (1359818055569 / 145000000000 : ℝ) (by norm_num) hl hh
    (cp1417.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound127 (n : ℕ) (hl : 11872 ≤ n) (hh : n ≤ 11927) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11872:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (69004150335931 / 7355000000000 : ℝ) ≤ Real.log (11872:ℝ) := by linarith
  exact interval 11872 11927 1423 n (69004150335931 / 7355000000000 : ℝ) (by norm_num) hl hh
    (cp1423.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound128 (n : ℕ) (hl : 11928 ≤ n) (hh : n ≤ 11984) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11928:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (46135349952563 / 4915000000000 : ℝ) ≤ Real.log (11928:ℝ) := by linarith
  exact interval 11928 11984 1429 n (46135349952563 / 4915000000000 : ℝ) (by norm_num) hl hh
    (cp1429.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound129 (n : ℕ) (hl : 11985 ≤ n) (hh : n ≤ 12058) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 0
  norm_num at hs
  have ht := log_lower (x := (11985:ℝ)) (b := 11664) (by norm_num) (by norm_num)
  have hq : (370162404553463 / 39415000000000 : ℝ) ≤ Real.log (11985:ℝ) := by linarith
  exact interval 11985 12058 1437 n (370162404553463 / 39415000000000 : ℝ) (by norm_num) hl hh
    (cp1437.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound130 (n : ℕ) (hl : 12059 ≤ n) (hh : n ≤ 12126) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 1 3
  norm_num at hs
  have ht := log_lower (x := (12059:ℝ)) (b := 12000) (by norm_num) (by norm_num)
  have hq : (2260960532992871 / 240590000000000 : ℝ) ≤ Real.log (12059:ℝ) := by linarith
  exact interval 12059 12126 1444 n (2260960532992871 / 240590000000000 : ℝ) (by norm_num) hl hh
    (cp1444.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound131 (n : ℕ) (hl : 12127 ≤ n) (hh : n ≤ 12201) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 1 3
  norm_num at hs
  have ht := log_lower (x := (12127:ℝ)) (b := 12000) (by norm_num) (by norm_num)
  have hq : (2268707543103163 / 241270000000000 : ℝ) ≤ Real.log (12127:ℝ) := by linarith
  exact interval 12127 12201 1452 n (2268707543103163 / 241270000000000 : ℝ) (by norm_num) hl hh
    (cp1452.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound132 (n : ℕ) (hl : 12202 ≤ n) (hh : n ≤ 12260) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 5 2
  norm_num at hs
  have ht := log_lower (x := (12202:ℝ)) (b := 12150) (by norm_num) (by norm_num)
  have hq : (35802596322357 / 3805000000000 : ℝ) ≤ Real.log (12202:ℝ) := by linarith
  exact interval 12202 12260 1458 n (35802596322357 / 3805000000000 : ℝ) (by norm_num) hl hh
    (cp1458.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound133 (n : ℕ) (hl : 12261 ≤ n) (hh : n ≤ 12326) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 5 2
  norm_num at hs
  have ht := log_lower (x := (12261:ℝ)) (b := 12150) (by norm_num) (by norm_num)
  have hq : (383015860742469 / 40685000000000 : ℝ) ≤ Real.log (12261:ℝ) := by linarith
  exact interval 12261 12326 1465 n (383015860742469 / 40685000000000 : ℝ) (by norm_num) hl hh
    (cp1465.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound134 (n : ℕ) (hl : 12327 ≤ n) (hh : n ≤ 12393) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 1 0
  norm_num at hs
  have ht := log_lower (x := (12327:ℝ)) (b := 12288) (by norm_num) (by norm_num)
  have hq : (154574770398961 / 16410000000000 : ℝ) ≤ Real.log (12327:ℝ) := by linarith
  exact interval 12327 12393 1472 n (154574770398961 / 16410000000000 : ℝ) (by norm_num) hl hh
    (cp1472.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound135 (n : ℕ) (hl : 12394 ≤ n) (hh : n ≤ 12460) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 1 0
  norm_num at hs
  have ht := log_lower (x := (12394:ℝ)) (b := 12288) (by norm_num) (by norm_num)
  have hq : (1163135264773661 / 123410000000000 : ℝ) ≤ Real.log (12394:ℝ) := by linarith
  exact interval 12394 12460 1479 n (1163135264773661 / 123410000000000 : ℝ) (by norm_num) hl hh
    (cp1479.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound136 (n : ℕ) (hl : 12461 ≤ n) (hh : n ≤ 12535) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 1 0
  norm_num at hs
  have ht := log_lower (x := (12461:ℝ)) (b := 12288) (by norm_num) (by norm_num)
  have hq : (2333919503110229 / 247490000000000 : ℝ) ≤ Real.log (12461:ℝ) := by linarith
  exact interval 12461 12535 1487 n (2333919503110229 / 247490000000000 : ℝ) (by norm_num) hl hh
    (cp1487.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound137 (n : ℕ) (hl : 12536 ≤ n) (hh : n ≤ 12620) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 5
  norm_num at hs
  have ht := log_lower (x := (12536:ℝ)) (b := 12500) (by norm_num) (by norm_num)
  have hq : (590621758684239 / 62590000000000 : ℝ) ≤ Real.log (12536:ℝ) := by linarith
  exact interval 12536 12620 1496 n (590621758684239 / 62590000000000 : ℝ) (by norm_num) hl hh
    (cp1496.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound138 (n : ℕ) (hl : 12621 ≤ n) (hh : n ≤ 12732) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 5
  norm_num at hs
  have ht := log_lower (x := (12621:ℝ)) (b := 12500) (by norm_num) (by norm_num)
  have hq : (2372205496070741 / 251210000000000 : ℝ) ≤ Real.log (12621:ℝ) := by linarith
  exact interval 12621 12732 1508 n (2372205496070741 / 251210000000000 : ℝ) (by norm_num) hl hh
    (cp1508.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound139 (n : ℕ) (hl : 12733 ≤ n) (hh : n ≤ 12838) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 5
  norm_num at hs
  have ht := log_lower (x := (12733:ℝ)) (b := 12500) (by norm_num) (by norm_num)
  have hq : (2385010998063493 / 252330000000000 : ℝ) ≤ Real.log (12733:ℝ) := by linarith
  exact interval 12733 12838 1519 n (2385010998063493 / 252330000000000 : ℝ) (by norm_num) hl hh
    (cp1519.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound140 (n : ℕ) (hl : 12839 ≤ n) (hh : n ≤ 12944) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 0 2
  norm_num at hs
  have ht := log_lower (x := (12839:ℝ)) (b := 12800) (by norm_num) (by norm_num)
  have hq : (2425511622683247 / 256390000000000 : ℝ) ≤ Real.log (12839:ℝ) := by linarith
  exact interval 12839 12944 1530 n (2425511622683247 / 256390000000000 : ℝ) (by norm_num) hl hh
    (cp1530.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound141 (n : ℕ) (hl : 12945 ≤ n) (hh : n ≤ 13049) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 0 2
  norm_num at hs
  have ht := log_lower (x := (12945:ℝ)) (b := 12800) (by norm_num) (by norm_num)
  have hq : (487531251031477 / 51490000000000 : ℝ) ≤ Real.log (12945:ℝ) := by linarith
  exact interval 12945 13049 1541 n (487531251031477 / 51490000000000 : ℝ) (by norm_num) hl hh
    (cp1541.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound142 (n : ℕ) (hl : 13050 ≤ n) (hh : n ≤ 13181) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 4 1
  norm_num at hs
  have ht := log_lower (x := (13050:ℝ)) (b := 12960) (by norm_num) (by norm_num)
  have hq : (13693605188471 / 1445000000000 : ℝ) ≤ Real.log (13050:ℝ) := by linarith
  exact interval 13050 13181 1555 n (13693605188471 / 1445000000000 : ℝ) (by norm_num) hl hh
    (cp1555.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound143 (n : ℕ) (hl : 13182 ≤ n) (hh : n ≤ 13307) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 0
  norm_num at hs
  have ht := log_lower (x := (13182:ℝ)) (b := 13122) (by norm_num) (by norm_num)
  have hq : (12996652318971 / 1370000000000 : ℝ) ≤ Real.log (13182:ℝ) := by linarith
  exact interval 13182 13307 1568 n (12996652318971 / 1370000000000 : ℝ) (by norm_num) hl hh
    (cp1568.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound144 (n : ℕ) (hl : 13308 ≤ n) (hh : n ≤ 13415) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 0
  norm_num at hs
  have ht := log_lower (x := (13308:ℝ)) (b := 13122) (by norm_num) (by norm_num)
  have hq : (83660820751923 / 8810000000000 : ℝ) ≤ Real.log (13308:ℝ) := by linarith
  exact interval 13308 13415 1579 n (83660820751923 / 8810000000000 : ℝ) (by norm_num) hl hh
    (cp1579.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound145 (n : ℕ) (hl : 13416 ≤ n) (hh : n ≤ 13521) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 0
  norm_num at hs
  have ht := log_lower (x := (13416:ℝ)) (b := 13122) (by norm_num) (by norm_num)
  have hq : (420370871947509 / 44230000000000 : ℝ) ≤ Real.log (13416:ℝ) := by linarith
  exact interval 13416 13521 1590 n (420370871947509 / 44230000000000 : ℝ) (by norm_num) hl hh
    (cp1590.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound146 (n : ℕ) (hl : 13522 ≤ n) (hh : n ≤ 13627) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 3
  norm_num at hs
  have ht := log_lower (x := (13522:ℝ)) (b := 13500) (by norm_num) (by norm_num)
  have hq : (128517621895093 / 13511000000000 : ℝ) ≤ Real.log (13522:ℝ) := by linarith
  exact interval 13522 13627 1601 n (128517621895093 / 13511000000000 : ℝ) (by norm_num) hl hh
    (cp1601.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound147 (n : ℕ) (hl : 13628 ≤ n) (hh : n ≤ 13725) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 3
  norm_num at hs
  have ht := log_lower (x := (13628:ℝ)) (b := 13500) (by norm_num) (by norm_num)
  have hq : (32281918869533 / 3391000000000 : ℝ) ≤ Real.log (13628:ℝ) := by linarith
  exact interval 13628 13725 1611 n (32281918869533 / 3391000000000 : ℝ) (by norm_num) hl hh
    (cp1611.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound148 (n : ℕ) (hl : 13726 ≤ n) (hh : n ≤ 13847) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 3
  norm_num at hs
  have ht := log_lower (x := (13726:ℝ)) (b := 13500) (by norm_num) (by norm_num)
  have hq : (129691687281319 / 13613000000000 : ℝ) ≤ Real.log (13726:ℝ) := by linarith
  exact interval 13726 13847 1624 n (129691687281319 / 13613000000000 : ℝ) (by norm_num) hl hh
    (cp1624.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound149 (n : ℕ) (hl : 13848 ≤ n) (hh : n ≤ 13964) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (13848:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (54974440979473 / 5765000000000 : ℝ) ≤ Real.log (13848:ℝ) := by linarith
  exact interval 13848 13964 1636 n (54974440979473 / 5765000000000 : ℝ) (by norm_num) hl hh
    (cp1636.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound150 (n : ℕ) (hl : 13965 ≤ n) (hh : n ≤ 14089) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (13965:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (442044689325983 / 46315000000000 : ℝ) ≤ Real.log (13965:ℝ) := by linarith
  exact interval 13965 14089 1649 n (442044689325983 / 46315000000000 : ℝ) (by norm_num) hl hh
    (cp1649.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound151 (n : ℕ) (hl : 14090 ≤ n) (hh : n ≤ 14215) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (14090:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (666671459454037 / 69785000000000 : ℝ) ≤ Real.log (14090:ℝ) := by linarith
  exact interval 14090 14215 1662 n (666671459454037 / 69785000000000 : ℝ) (by norm_num) hl hh
    (cp1662.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound152 (n : ℕ) (hl : 14216 ≤ n) (hh : n ≤ 14307) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (14216:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (33515236016141 / 3505000000000 : ℝ) ≤ Real.log (14216:ℝ) := by linarith
  exact interval 14216 14307 1671 n (33515236016141 / 3505000000000 : ℝ) (by norm_num) hl hh
    (cp1671.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound153 (n : ℕ) (hl : 14308 ≤ n) (hh : n ≤ 14378) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (14308:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (336478788732553 / 35165000000000 : ℝ) ≤ Real.log (14308:ℝ) := by linarith
  exact interval 14308 14378 1678 n (336478788732553 / 35165000000000 : ℝ) (by norm_num) hl hh
    (cp1678.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound154 (n : ℕ) (hl : 14379 ≤ n) (hh : n ≤ 14437) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 0
  norm_num at hs
  have ht := log_lower (x := (14379:ℝ)) (b := 13824) (by norm_num) (by norm_num)
  have hq : (450003260752841 / 47005000000000 : ℝ) ≤ Real.log (14379:ℝ) := by linarith
  exact interval 14379 14437 1684 n (450003260752841 / 47005000000000 : ℝ) (by norm_num) hl hh
    (cp1684.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound155 (n : ℕ) (hl : 14438 ≤ n) (hh : n ≤ 14521) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 2 2
  norm_num at hs
  have ht := log_lower (x := (14438:ℝ)) (b := 14400) (by norm_num) (by norm_num)
  have hq : (690498434235723 / 72095000000000 : ℝ) ≤ Real.log (14438:ℝ) := by linarith
  exact interval 14438 14521 1693 n (690498434235723 / 72095000000000 : ℝ) (by norm_num) hl hh
    (cp1693.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound156 (n : ℕ) (hl : 14522 ≤ n) (hh : n ≤ 14591) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 2 2
  norm_num at hs
  have ht := log_lower (x := (14522:ℝ)) (b := 14400) (by norm_num) (by norm_num)
  have hq : (692929180767237 / 72305000000000 : ℝ) ≤ Real.log (14522:ℝ) := by linarith
  exact interval 14522 14591 1700 n (692929180767237 / 72305000000000 : ℝ) (by norm_num) hl hh
    (cp1700.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound157 (n : ℕ) (hl : 14592 ≤ n) (hh : n ≤ 14677) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 1
  norm_num at hs
  have ht := log_lower (x := (14592:ℝ)) (b := 14580) (by norm_num) (by norm_num)
  have hq : (233089839954809 / 24310000000000 : ℝ) ≤ Real.log (14592:ℝ) := by linarith
  exact interval 14592 14677 1709 n (233089839954809 / 24310000000000 : ℝ) (by norm_num) hl hh
    (cp1709.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound158 (n : ℕ) (hl : 14678 ≤ n) (hh : n ≤ 14764) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 1
  norm_num at hs
  have ht := log_lower (x := (14678:ℝ)) (b := 14580) (by norm_num) (by norm_num)
  have hq : (1403521624310531 / 146290000000000 : ℝ) ≤ Real.log (14678:ℝ) := by linarith
  exact interval 14678 14764 1718 n (1403521624310531 / 146290000000000 : ℝ) (by norm_num) hl hh
    (cp1718.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound159 (n : ℕ) (hl : 14765 ≤ n) (hh : n ≤ 14869) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 1
  norm_num at hs
  have ht := log_lower (x := (14765:ℝ)) (b := 14580) (by norm_num) (by norm_num)
  have hq : (563424858368891 / 58690000000000 : ℝ) ≤ Real.log (14765:ℝ) := by linarith
  exact interval 14765 14869 1729 n (563424858368891 / 58690000000000 : ℝ) (by norm_num) hl hh
    (cp1729.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound160 (n : ℕ) (hl : 14870 ≤ n) (hh : n ≤ 14993) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 1
  norm_num at hs
  have ht := log_lower (x := (14870:ℝ)) (b := 14580) (by norm_num) (by norm_num)
  have hq : (56585821362971 / 5890000000000 : ℝ) ≤ Real.log (14870:ℝ) := by linarith
  exact interval 14870 14993 1742 n (56585821362971 / 5890000000000 : ℝ) (by norm_num) hl hh
    (cp1742.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound161 (n : ℕ) (hl : 14994 ≤ n) (hh : n ≤ 15111) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 1
  norm_num at hs
  have ht := log_lower (x := (14994:ℝ)) (b := 14580) (by norm_num) (by norm_num)
  have hq : (157981080644077 / 16430000000000 : ℝ) ≤ Real.log (14994:ℝ) := by linarith
  exact interval 14994 15111 1754 n (157981080644077 / 16430000000000 : ℝ) (by norm_num) hl hh
    (cp1754.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound162 (n : ℕ) (hl : 15112 ≤ n) (hh : n ≤ 15220) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 1 4
  norm_num at hs
  have ht := log_lower (x := (15112:ℝ)) (b := 15000) (by norm_num) (by norm_num)
  have hq : (45277364776813 / 4705000000000 : ℝ) ≤ Real.log (15112:ℝ) := by linarith
  exact interval 15112 15220 1765 n (45277364776813 / 4705000000000 : ℝ) (by norm_num) hl hh
    (cp1765.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound163 (n : ℕ) (hl : 15221 ≤ n) (hh : n ≤ 15327) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 1 4
  norm_num at hs
  have ht := log_lower (x := (15221:ℝ)) (b := 15000) (by norm_num) (by norm_num)
  have hq : (1455206286843853 / 151105000000000 : ℝ) ≤ Real.log (15221:ℝ) := by linarith
  exact interval 15221 15327 1776 n (1455206286843853 / 151105000000000 : ℝ) (by norm_num) hl hh
    (cp1776.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound164 (n : ℕ) (hl : 15328 ≤ n) (hh : n ≤ 15461) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 1 4
  norm_num at hs
  have ht := log_lower (x := (15328:ℝ)) (b := 15000) (by norm_num) (by norm_num)
  have hq : (182677592846863 / 18955000000000 : ℝ) ≤ Real.log (15328:ℝ) := by linarith
  exact interval 15328 15461 1790 n (182677592846863 / 18955000000000 : ℝ) (by norm_num) hl hh
    (cp1790.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound165 (n : ℕ) (hl : 15462 ≤ n) (hh : n ≤ 15614) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 1 1
  norm_num at hs
  have ht := log_lower (x := (15462:ℝ)) (b := 15360) (by norm_num) (by norm_num)
  have hq : (247761122667603 / 25685000000000 : ℝ) ≤ Real.log (15462:ℝ) := by linarith
  exact interval 15462 15614 1806 n (247761122667603 / 25685000000000 : ℝ) (by norm_num) hl hh
    (cp1806.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound166 (n : ℕ) (hl : 15615 ≤ n) (hh : n ≤ 15753) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 5 0
  norm_num at hs
  have ht := log_lower (x := (15615:ℝ)) (b := 15552) (by norm_num) (by norm_num)
  have hq : (334386838876509 / 34630000000000 : ℝ) ≤ Real.log (15615:ℝ) := by linarith
  exact interval 15615 15753 1820 n (334386838876509 / 34630000000000 : ℝ) (by norm_num) hl hh
    (cp1820.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound167 (n : ℕ) (hl : 15754 ≤ n) (hh : n ≤ 15917) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 0 6
  norm_num at hs
  have ht := log_lower (x := (15754:ℝ)) (b := 15625) (by norm_num) (by norm_num)
  have hq : (1516366567501851 / 156895000000000 : ℝ) ≤ Real.log (15754:ℝ) := by linarith
  exact interval 15754 15917 1837 n (1516366567501851 / 156895000000000 : ℝ) (by norm_num) hl hh
    (cp1837.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound168 (n : ℕ) (hl : 15918 ≤ n) (hh : n ≤ 16092) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 0 6
  norm_num at hs
  have ht := log_lower (x := (15918:ℝ)) (b := 15625) (by norm_num) (by norm_num)
  have hq : (1525925002030367 / 157715000000000 : ℝ) ≤ Real.log (15918:ℝ) := by linarith
  exact interval 15918 16092 1855 n (1525925002030367 / 157715000000000 : ℝ) (by norm_num) hl hh
    (cp1855.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound169 (n : ℕ) (hl : 16093 ≤ n) (hh : n ≤ 16269) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 0 3
  norm_num at hs
  have ht := log_lower (x := (16093:ℝ)) (b := 16000) (by norm_num) (by norm_num)
  have hq : (310857279959907 / 32093000000000 : ℝ) ≤ Real.log (16093:ℝ) := by linarith
  exact interval 16093 16269 1873 n (310857279959907 / 32093000000000 : ℝ) (by norm_num) hl hh
    (cp1873.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound170 (n : ℕ) (hl : 16270 ≤ n) (hh : n ≤ 16437) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 4 2
  norm_num at hs
  have ht := log_lower (x := (16270:ℝ)) (b := 16200) (by norm_num) (by norm_num)
  have hq : (62972825777633 / 6494000000000 : ℝ) ≤ Real.log (16270:ℝ) := by linarith
  exact interval 16270 16437 1890 n (62972825777633 / 6494000000000 : ℝ) (by norm_num) hl hh
    (cp1890.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound171 (n : ℕ) (hl : 16438 ≤ n) (hh : n ≤ 16587) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 0 0
  norm_num at hs
  have ht := log_lower (x := (16438:ℝ)) (b := 16384) (by norm_num) (by norm_num)
  have hq : (796536686313231 / 82055000000000 : ℝ) ≤ Real.log (16438:ℝ) := by linarith
  exact interval 16438 16587 1905 n (796536686313231 / 82055000000000 : ℝ) (by norm_num) hl hh
    (cp1905.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound172 (n : ℕ) (hl : 16588 ≤ n) (hh : n ≤ 16726) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 0 0
  norm_num at hs
  have ht := log_lower (x := (16588:ℝ)) (b := 16384) (by norm_num) (by norm_num)
  have hq : (400462854504903 / 41215000000000 : ℝ) ≤ Real.log (16588:ℝ) := by linarith
  exact interval 16588 16726 1919 n (400462854504903 / 41215000000000 : ℝ) (by norm_num) hl hh
    (cp1919.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound173 (n : ℕ) (hl : 16727 ≤ n) (hh : n ≤ 16864) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 0 0
  norm_num at hs
  have ht := log_lower (x := (16727:ℝ)) (b := 16384) (by norm_num) (by norm_num)
  have hq : (1609985740083931 / 165555000000000 : ℝ) ≤ Real.log (16727:ℝ) := by linarith
  exact interval 16727 16864 1933 n (1609985740083931 / 165555000000000 : ℝ) (by norm_num) hl hh
    (cp1933.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound174 (n : ℕ) (hl : 16865 ≤ n) (hh : n ≤ 16976) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 0 0
  norm_num at hs
  have ht := log_lower (x := (16865:ℝ)) (b := 16384) (by norm_num) (by norm_num)
  have hq : (1618061541845629 / 166245000000000 : ℝ) ≤ Real.log (16865:ℝ) := by linarith
  exact interval 16865 16976 1944 n (1618061541845629 / 166245000000000 : ℝ) (by norm_num) hl hh
    (cp1944.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound175 (n : ℕ) (hl : 16977 ≤ n) (hh : n ≤ 17094) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 4
  norm_num at hs
  have ht := log_lower (x := (16977:ℝ)) (b := 16875) (by norm_num) (by norm_num)
  have hq : (274754531999687 / 28210000000000 : ℝ) ≤ Real.log (16977:ℝ) := by linarith
  exact interval 16977 17094 1956 n (274754531999687 / 28210000000000 : ℝ) (by norm_num) hl hh
    (cp1956.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound176 (n : ℕ) (hl : 17095 ≤ n) (hh : n ≤ 17230) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 4
  norm_num at hs
  have ht := log_lower (x := (17095:ℝ)) (b := 16875) (by norm_num) (by norm_num)
  have hq : (331090001844359 / 33970000000000 : ℝ) ≤ Real.log (17095:ℝ) := by linarith
  exact interval 17095 17230 1970 n (331090001844359 / 33970000000000 : ℝ) (by norm_num) hl hh
    (cp1970.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound177 (n : ℕ) (hl : 17231 ≤ n) (hh : n ≤ 17368) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 4
  norm_num at hs
  have ht := log_lower (x := (17231:ℝ)) (b := 16875) (by norm_num) (by norm_num)
  have hq : (1663428849411791 / 170530000000000 : ℝ) ≤ Real.log (17231:ℝ) := by linarith
  exact interval 17231 17368 1984 n (1663428849411791 / 170530000000000 : ℝ) (by norm_num) hl hh
    (cp1984.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound178 (n : ℕ) (hl : 17369 ≤ n) (hh : n ≤ 17489) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 3 1
  norm_num at hs
  have ht := log_lower (x := (17369:ℝ)) (b := 17280) (by norm_num) (by norm_num)
  have hq : (3382588623274951 / 346490000000000 : ℝ) ≤ Real.log (17369:ℝ) := by linarith
  exact interval 17369 17489 1996 n (3382588623274951 / 346490000000000 : ℝ) (by norm_num) hl hh
    (cp1996.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound179 (n : ℕ) (hl : 17490 ≤ n) (hh : n ≤ 17644) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 3 1
  norm_num at hs
  have ht := log_lower (x := (17490:ℝ)) (b := 17280) (by norm_num) (by norm_num)
  have hq : (113227165412441 / 11590000000000 : ℝ) ≤ Real.log (17490:ℝ) := by linarith
  exact interval 17490 17644 2012 n (113227165412441 / 11590000000000 : ℝ) (by norm_num) hl hh
    (cp2012.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound180 (n : ℕ) (hl : 17645 ≤ n) (hh : n ≤ 17793) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 0
  norm_num at hs
  have ht := log_lower (x := (17645:ℝ)) (b := 17496) (by norm_num) (by norm_num)
  have hq : (859039990500041 / 87852500000000 : ℝ) ≤ Real.log (17645:ℝ) := by linarith
  exact interval 17645 17793 2027 n (859039990500041 / 87852500000000 : ℝ) (by norm_num) hl hh
    (cp2027.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound181 (n : ℕ) (hl : 17794 ≤ n) (hh : n ≤ 17942) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 0
  norm_num at hs
  have ht := log_lower (x := (17794:ℝ)) (b := 17496) (by norm_num) (by norm_num)
  have hq : (86342421401629 / 8822500000000 : ℝ) ≤ Real.log (17794:ℝ) := by linarith
  exact interval 17794 17942 2042 n (86342421401629 / 8822500000000 : ℝ) (by norm_num) hl hh
    (cp2042.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound182 (n : ℕ) (hl : 17943 ≤ n) (hh : n ≤ 18091) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 0
  norm_num at hs
  have ht := log_lower (x := (17943:ℝ)) (b := 17496) (by norm_num) (by norm_num)
  have hq : (289269479177513 / 29532500000000 : ℝ) ≤ Real.log (17943:ℝ) := by linarith
  exact interval 17943 18091 2057 n (289269479177513 / 29532500000000 : ℝ) (by norm_num) hl hh
    (cp2057.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound183 (n : ℕ) (hl : 18092 ≤ n) (hh : n ≤ 18249) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 2 3
  norm_num at hs
  have ht := log_lower (x := (18092:ℝ)) (b := 18000) (by norm_num) (by norm_num)
  have hq : (884545002377073 / 90230000000000 : ℝ) ≤ Real.log (18092:ℝ) := by linarith
  exact interval 18092 18249 2073 n (884545002377073 / 90230000000000 : ℝ) (by norm_num) hl hh
    (cp2073.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound184 (n : ℕ) (hl : 18250 ≤ n) (hh : n ≤ 18416) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 6 2
  norm_num at hs
  have ht := log_lower (x := (18250:ℝ)) (b := 18225) (by norm_num) (by norm_num)
  have hq : (35788979504051 / 3647500000000 : ℝ) ≤ Real.log (18250:ℝ) := by linarith
  exact interval 18250 18416 2090 n (35788979504051 / 3647500000000 : ℝ) (by norm_num) hl hh
    (cp2090.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound185 (n : ℕ) (hl : 18417 ≤ n) (hh : n ≤ 18603) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 6 2
  norm_num at hs
  have ht := log_lower (x := (18417:ℝ)) (b := 18225) (by norm_num) (by norm_num)
  have hq : (149942565340123 / 15267500000000 : ℝ) ≤ Real.log (18417:ℝ) := by linarith
  exact interval 18417 18603 2109 n (149942565340123 / 15267500000000 : ℝ) (by norm_num) hl hh
    (cp2109.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound186 (n : ℕ) (hl : 18604 ≤ n) (hh : n ≤ 18792) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 2 0
  norm_num at hs
  have ht := log_lower (x := (18604:ℝ)) (b := 18432) (by norm_num) (by norm_num)
  have hq : (910264495248177 / 92590000000000 : ℝ) ≤ Real.log (18604:ℝ) := by linarith
  exact interval 18604 18792 2128 n (910264495248177 / 92590000000000 : ℝ) (by norm_num) hl hh
    (cp2128.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound187 (n : ℕ) (hl : 18793 ≤ n) (hh : n ≤ 18955) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 5
  norm_num at hs
  have ht := log_lower (x := (18793:ℝ)) (b := 18750) (by norm_num) (by norm_num)
  have hq : (3694696634445529 / 375430000000000 : ℝ) ≤ Real.log (18793:ℝ) := by linarith
  exact interval 18793 18955 2144 n (3694696634445529 / 375430000000000 : ℝ) (by norm_num) hl hh
    (cp2144.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound188 (n : ℕ) (hl : 18956 ≤ n) (hh : n ≤ 19071) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 5
  norm_num at hs
  have ht := log_lower (x := (18956:ℝ)) (b := 18750) (by norm_num) (by norm_num)
  have hq : (1856997060682459 / 188530000000000 : ℝ) ≤ Real.log (18956:ℝ) := by linarith
  exact interval 18956 19071 2155 n (1856997060682459 / 188530000000000 : ℝ) (by norm_num) hl hh
    (cp2155.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound189 (n : ℕ) (hl : 19072 ≤ n) (hh : n ≤ 19173) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 5
  norm_num at hs
  have ht := log_lower (x := (19072:ℝ)) (b := 18750) (by norm_num) (by norm_num)
  have hq : (1863863651120033 / 189110000000000 : ℝ) ≤ Real.log (19072:ℝ) := by linarith
  exact interval 19072 19173 2165 n (1863863651120033 / 189110000000000 : ℝ) (by norm_num) hl hh
    (cp2165.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound190 (n : ℕ) (hl : 19174 ≤ n) (hh : n ≤ 19264) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 5
  norm_num at hs
  have ht := log_lower (x := (19174:ℝ)) (b := 18750) (by norm_num) (by norm_num)
  have hq : (934950757562743 / 94810000000000 : ℝ) ≤ Real.log (19174:ℝ) := by linarith
  exact interval 19174 19264 2174 n (934950757562743 / 94810000000000 : ℝ) (by norm_num) hl hh
    (cp2174.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound191 (n : ℕ) (hl : 19265 ≤ n) (hh : n ≤ 19363) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 1 2
  norm_num at hs
  have ht := log_lower (x := (19265:ℝ)) (b := 19200) (by norm_num) (by norm_num)
  have hq : (151798972236923 / 15386000000000 : ℝ) ≤ Real.log (19265:ℝ) := by linarith
  exact interval 19265 19363 2184 n (151798972236923 / 15386000000000 : ℝ) (by norm_num) hl hh
    (cp2184.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound192 (n : ℕ) (hl : 19364 ≤ n) (hh : n ≤ 19436) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 1 2
  norm_num at hs
  have ht := log_lower (x := (19364:ℝ)) (b := 19200) (by norm_num) (by norm_num)
  have hq : (190335917241151 / 19282000000000 : ℝ) ≤ Real.log (19364:ℝ) := by linarith
  exact interval 19364 19436 2191 n (190335917241151 / 19282000000000 : ℝ) (by norm_num) hl hh
    (cp2191.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound193 (n : ℕ) (hl : 19437 ≤ n) (hh : n ≤ 19551) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 1 2
  norm_num at hs
  have ht := log_lower (x := (19437:ℝ)) (b := 19200) (by norm_num) (by norm_num)
  have hq : (254358539378569 / 25758000000000 : ℝ) ≤ Real.log (19437:ℝ) := by linarith
  exact interval 19437 19551 2203 n (254358539378569 / 25758000000000 : ℝ) (by norm_num) hl hh
    (cp2203.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound194 (n : ℕ) (hl : 19552 ≤ n) (hh : n ≤ 19688) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 5 1
  norm_num at hs
  have ht := log_lower (x := (19552:ℝ)) (b := 19440) (by norm_num) (by norm_num)
  have hq : (6019897410303 / 609250000000 : ℝ) ≤ Real.log (19552:ℝ) := by linarith
  exact interval 19552 19688 2217 n (6019897410303 / 609250000000 : ℝ) (by norm_num) hl hh
    (cp2217.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound195 (n : ℕ) (hl : 19689 ≤ n) (hh : n ≤ 19802) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 9 0
  norm_num at hs
  have ht := log_lower (x := (19689:ℝ)) (b := 19683) (by norm_num) (by norm_num)
  have hq : (64883844534233 / 6562000000000 : ℝ) ≤ Real.log (19689:ℝ) := by linarith
  exact interval 19689 19802 2228 n (64883844534233 / 6562000000000 : ℝ) (by norm_num) hl hh
    (cp2228.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound196 (n : ℕ) (hl : 19803 ≤ n) (hh : n ≤ 19930) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 9 0
  norm_num at hs
  have ht := log_lower (x := (19803:ℝ)) (b := 19683) (by norm_num) (by norm_num)
  have hq : (130219414471133 / 13162000000000 : ℝ) ≤ Real.log (19803:ℝ) := by linarith
  exact interval 19803 19930 2241 n (130219414471133 / 13162000000000 : ℝ) (by norm_num) hl hh
    (cp2241.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound197 (n : ℕ) (hl : 19931 ≤ n) (hh : n ≤ 20051) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 9 0
  norm_num at hs
  have ht := log_lower (x := (19931:ℝ)) (b := 19683) (by norm_num) (by norm_num)
  have hq : (392179844769751 / 39614000000000 : ℝ) ≤ Real.log (19931:ℝ) := by linarith
  exact interval 19931 20051 2253 n (392179844769751 / 39614000000000 : ℝ) (by norm_num) hl hh
    (cp2253.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound198 (n : ℕ) (hl : 20052 ≤ n) (hh : n ≤ 20198) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 0 4
  norm_num at hs
  have ht := log_lower (x := (20052:ℝ)) (b := 20000) (by norm_num) (by norm_num)
  have hq : (991896208451591 / 100130000000000 : ℝ) ≤ Real.log (20052:ℝ) := by linarith
  exact interval 20052 20198 2268 n (991896208451591 / 100130000000000 : ℝ) (by norm_num) hl hh
    (cp2268.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound199 (n : ℕ) (hl : 20199 ≤ n) (hh : n ≤ 20358) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 0 4
  norm_num at hs
  have ht := log_lower (x := (20199:ℝ)) (b := 20000) (by norm_num) (by norm_num)
  have hq : (3985082960505893 / 401990000000000 : ℝ) ≤ Real.log (20199:ℝ) := by linarith
  exact interval 20199 20358 2284 n (3985082960505893 / 401990000000000 : ℝ) (by norm_num) hl hh
    (cp2284.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound200 (n : ℕ) (hl : 20359 ≤ n) (hh : n ≤ 20527) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 4 3
  norm_num at hs
  have ht := log_lower (x := (20359:ℝ)) (b := 20250) (by norm_num) (by norm_num)
  have hq : (503616490101701 / 50761250000000 : ℝ) ≤ Real.log (20359:ℝ) := by linarith
  exact interval 20359 20527 2301 n (503616490101701 / 50761250000000 : ℝ) (by norm_num) hl hh
    (cp2301.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound201 (n : ℕ) (hl : 20528 ≤ n) (hh : n ≤ 20680) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 0 1
  norm_num at hs
  have ht := log_lower (x := (20528:ℝ)) (b := 20480) (by norm_num) (by norm_num)
  have hq : (254494240465317 / 25630000000000 : ℝ) ≤ Real.log (20528:ℝ) := by linarith
  exact interval 20528 20680 2316 n (254494240465317 / 25630000000000 : ℝ) (by norm_num) hl hh
    (cp2316.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound202 (n : ℕ) (hl : 20681 ≤ n) (hh : n ≤ 20814) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 0 1
  norm_num at hs
  have ht := log_lower (x := (20681:ℝ)) (b := 20480) (by norm_num) (by norm_num)
  have hq : (4090156469681199 / 411610000000000 : ℝ) ≤ Real.log (20681:ℝ) := by linarith
  exact interval 20681 20814 2329 n (4090156469681199 / 411610000000000 : ℝ) (by norm_num) hl hh
    (cp2329.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound203 (n : ℕ) (hl : 20815 ≤ n) (hh : n ≤ 20963) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (20815:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (1032898561767541 / 103877500000000 : ℝ) ≤ Real.log (20815:ℝ) := by linarith
  exact interval 20815 20963 2344 n (1032898561767541 / 103877500000000 : ℝ) (by norm_num) hl hh
    (cp2344.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound204 (n : ℕ) (hl : 20964 ≤ n) (hh : n ≤ 21105) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (20964:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (3457820242249 / 347500000000 : ℝ) ≤ Real.log (20964:ℝ) := by linarith
  exact interval 20964 21105 2358 n (3457820242249 / 347500000000 : ℝ) (by norm_num) hl hh
    (cp2358.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound205 (n : ℕ) (hl : 21106 ≤ n) (hh : n ≤ 21246) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (21106:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (520792320058211 / 52302500000000 : ℝ) ≤ Real.log (21106:ℝ) := by linarith
  exact interval 21106 21246 2372 n (520792320058211 / 52302500000000 : ℝ) (by norm_num) hl hh
    (cp2372.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound206 (n : ℕ) (hl : 21247 ≤ n) (hh : n ≤ 21405) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (21247:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (1045793358491653 / 104957500000000 : ℝ) ≤ Real.log (21247:ℝ) := by linarith
  exact interval 21247 21405 2388 n (1045793358491653 / 104957500000000 : ℝ) (by norm_num) hl hh
    (cp2388.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound207 (n : ℕ) (hl : 21406 ≤ n) (hh : n ≤ 21558) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (21406:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (525269680031861 / 52677500000000 : ℝ) ≤ Real.log (21406:ℝ) := by linarith
  exact interval 21406 21558 2403 n (525269680031861 / 52677500000000 : ℝ) (by norm_num) hl hh
    (cp2403.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound208 (n : ℕ) (hl : 21559 ≤ n) (hh : n ≤ 21719) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 4 0
  norm_num at hs
  have ht := log_lower (x := (21559:ℝ)) (b := 20736) (by norm_num) (by norm_num)
  have hq : (211021253447369 / 21147500000000 : ℝ) ≤ Real.log (21559:ℝ) := by linarith
  exact interval 21559 21719 2419 n (211021253447369 / 21147500000000 : ℝ) (by norm_num) hl hh
    (cp2419.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound209 (n : ℕ) (hl : 21720 ≤ n) (hh : n ≤ 21889) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 3 2
  norm_num at hs
  have ht := log_lower (x := (21720:ℝ)) (b := 21600) (by norm_num) (by norm_num)
  have hq : (9012354853919 / 902500000000 : ℝ) ≤ Real.log (21720:ℝ) := by linarith
  exact interval 21720 21889 2436 n (9012354853919 / 902500000000 : ℝ) (by norm_num) hl hh
    (cp2436.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound210 (n : ℕ) (hl : 21890 ≤ n) (hh : n ≤ 22079) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 7 1
  norm_num at hs
  have ht := log_lower (x := (21890:ℝ)) (b := 21870) (by norm_num) (by norm_num)
  have hq : (54666004983187 / 5470000000000 : ℝ) ≤ Real.log (21890:ℝ) := by linarith
  exact interval 21890 22079 2455 n (54666004983187 / 5470000000000 : ℝ) (by norm_num) hl hh
    (cp2455.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound211 (n : ℕ) (hl : 22080 ≤ n) (hh : n ≤ 22281) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 7 1
  norm_num at hs
  have ht := log_lower (x := (22080:ℝ)) (b := 21870) (by norm_num) (by norm_num)
  have hq : (29307112358453 / 2930000000000 : ℝ) ≤ Real.log (22080:ℝ) := by linarith
  exact interval 22080 22281 2475 n (29307112358453 / 2930000000000 : ℝ) (by norm_num) hl hh
    (cp2475.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound212 (n : ℕ) (hl : 22282 ≤ n) (hh : n ≤ 22492) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 7 1
  norm_num at hs
  have ht := log_lower (x := (22282:ℝ)) (b := 21870) (by norm_num) (by norm_num)
  have hq : (552536556676799 / 55190000000000 : ℝ) ≤ Real.log (22282:ℝ) := by linarith
  exact interval 22282 22492 2496 n (552536556676799 / 55190000000000 : ℝ) (by norm_num) hl hh
    (cp2496.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound213 (n : ℕ) (hl : 22493 ≤ n) (hh : n ≤ 22687) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 7 1
  norm_num at hs
  have ht := log_lower (x := (22493:ℝ)) (b := 21870) (by norm_num) (by norm_num)
  have hq : (4445597411460923 / 443630000000000 : ℝ) ≤ Real.log (22493:ℝ) := by linarith
  exact interval 22493 22687 2515 n (4445597411460923 / 443630000000000 : ℝ) (by norm_num) hl hh
    (cp2515.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound214 (n : ℕ) (hl : 22688 ≤ n) (hh : n ≤ 22871) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 2 4
  norm_num at hs
  have ht := log_lower (x := (22688:ℝ)) (b := 22500) (by norm_num) (by norm_num)
  have hq : (283260734547699 / 28242500000000 : ℝ) ≤ Real.log (22688:ℝ) := by linarith
  exact interval 22688 22871 2533 n (283260734547699 / 28242500000000 : ℝ) (by norm_num) hl hh
    (cp2533.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound215 (n : ℕ) (hl : 22872 ≤ n) (hh : n ≤ 23082) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 2 4
  norm_num at hs
  have ht := log_lower (x := (22872:ℝ)) (b := 22500) (by norm_num) (by norm_num)
  have hq : (94881060221727 / 9452500000000 : ℝ) ≤ Real.log (22872:ℝ) := by linarith
  exact interval 22872 23082 2554 n (94881060221727 / 9452500000000 : ℝ) (by norm_num) hl hh
    (cp2554.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound216 (n : ℕ) (hl : 23083 ≤ n) (hh : n ≤ 23322) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 2 1
  norm_num at hs
  have ht := log_lower (x := (23083:ℝ)) (b := 23040) (by norm_num) (by norm_num)
  have hq : (57923867570847 / 5765375000000 : ℝ) ≤ Real.log (23083:ℝ) := by linarith
  exact interval 23083 23322 2578 n (57923867570847 / 5765375000000 : ℝ) (by norm_num) hl hh
    (cp2578.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound217 (n : ℕ) (hl : 23323 ≤ n) (hh : n ≤ 23548) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 2 1
  norm_num at hs
  have ht := log_lower (x := (23323:ℝ)) (b := 23040) (by norm_num) (by norm_num)
  have hq : (58285217184207 / 5795375000000 : ℝ) ≤ Real.log (23323:ℝ) := by linarith
  exact interval 23323 23548 2600 n (58285217184207 / 5795375000000 : ℝ) (by norm_num) hl hh
    (cp2600.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound218 (n : ℕ) (hl : 23549 ≤ n) (hh : n ≤ 23736) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 6 0
  norm_num at hs
  have ht := log_lower (x := (23549:ℝ)) (b := 23328) (by norm_num) (by norm_num)
  have hq : (188761276537081 / 18750800000000 : ℝ) ≤ Real.log (23549:ℝ) := by linarith
  exact interval 23549 23736 2618 n (188761276537081 / 18750800000000 : ℝ) (by norm_num) hl hh
    (cp2618.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound219 (n : ℕ) (hl : 23737 ≤ n) (hh : n ≤ 23939) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 6 0
  norm_num at hs
  have ht := log_lower (x := (23737:ℝ)) (b := 23328) (by norm_num) (by norm_num)
  have hq : (37933598748289 / 3765200000000 : ℝ) ≤ Real.log (23737:ℝ) := by linarith
  exact interval 23737 23939 2638 n (37933598748289 / 3765200000000 : ℝ) (by norm_num) hl hh
    (cp2638.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound220 (n : ℕ) (hl : 23940 ≤ n) (hh : n ≤ 24188) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 6 0
  norm_num at hs
  have ht := log_lower (x := (23940:ℝ)) (b := 23328) (by norm_num) (by norm_num)
  have hq : (5295751538989 / 525200000000 : ℝ) ≤ Real.log (23940:ℝ) := by linarith
  exact interval 23940 24188 2663 n (5295751538989 / 525200000000 : ℝ) (by norm_num) hl hh
    (cp2663.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound221 (n : ℕ) (hl : 24189 ≤ n) (hh : n ≤ 24480) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 1 3
  norm_num at hs
  have ht := log_lower (x := (24189:ℝ)) (b := 24000) (by norm_num) (by norm_num)
  have hq : (25333492451399 / 2509843750000 : ℝ) ≤ Real.log (24189:ℝ) := by linarith
  exact interval 24189 24480 2692 n (25333492451399 / 2509843750000 : ℝ) (by norm_num) hl hh
    (cp2692.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound222 (n : ℕ) (hl : 24481 ≤ n) (hh : n ≤ 24740) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 5 2
  norm_num at hs
  have ht := log_lower (x := (24481:ℝ)) (b := 24300) (by norm_num) (by norm_num)
  have hq : (4929638370308337 / 487810000000000 : ℝ) ≤ Real.log (24481:ℝ) := by linarith
  exact interval 24481 24740 2717 n (4929638370308337 / 487810000000000 : ℝ) (by norm_num) hl hh
    (cp2717.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound223 (n : ℕ) (hl : 24741 ≤ n) (hh : n ≤ 24951) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 1 0
  norm_num at hs
  have ht := log_lower (x := (24741:ℝ)) (b := 24576) (by norm_num) (by norm_num)
  have hq : (415751229677559 / 41097500000000 : ℝ) ≤ Real.log (24741:ℝ) := by linarith
  exact interval 24741 24951 2737 n (415751229677559 / 41097500000000 : ℝ) (by norm_num) hl hh
    (cp2737.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound224 (n : ℕ) (hl : 24952 ≤ n) (hh : n ≤ 25147) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 1 0
  norm_num at hs
  have ht := log_lower (x := (24952:ℝ)) (b := 24576) (by norm_num) (by norm_num)
  have hq : (156705182975471 / 15477500000000 : ℝ) ≤ Real.log (24952:ℝ) := by linarith
  exact interval 24952 25147 2756 n (156705182975471 / 15477500000000 : ℝ) (by norm_num) hl hh
    (cp2756.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound225 (n : ℕ) (hl : 25148 ≤ n) (hh : n ≤ 25342) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 0 5
  norm_num at hs
  have ht := log_lower (x := (25148:ℝ)) (b := 25000) (by norm_num) (by norm_num)
  have hq : (79394733831743 / 7835625000000 : ℝ) ≤ Real.log (25148:ℝ) := by linarith
  exact interval 25148 25342 2775 n (79394733831743 / 7835625000000 : ℝ) (by norm_num) hl hh
    (cp2775.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound226 (n : ℕ) (hl : 25343 ≤ n) (hh : n ≤ 25547) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 0 5
  norm_num at hs
  have ht := log_lower (x := (25343:ℝ)) (b := 25000) (by norm_num) (by norm_num)
  have hq : (319056868492577 / 31464375000000 : ℝ) ≤ Real.log (25343:ℝ) := by linarith
  exact interval 25343 25547 2795 n (319056868492577 / 31464375000000 : ℝ) (by norm_num) hl hh
    (cp2795.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound227 (n : ℕ) (hl : 25548 ≤ n) (hh : n ≤ 25734) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 0 5
  norm_num at hs
  have ht := log_lower (x := (25548:ℝ)) (b := 25000) (by norm_num) (by norm_num)
  have hq : (80152648275643 / 7898125000000 : ℝ) ≤ Real.log (25548:ℝ) := by linarith
  exact interval 25548 25734 2813 n (80152648275643 / 7898125000000 : ℝ) (by norm_num) hl hh
    (cp2813.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound228 (n : ℕ) (hl : 25735 ≤ n) (hh : n ≤ 25937) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 0 2
  norm_num at hs
  have ht := log_lower (x := (25735:ℝ)) (b := 25600) (by norm_num) (by norm_num)
  have hq : (260669047731423 / 25667500000000 : ℝ) ≤ Real.log (25735:ℝ) := by linarith
  exact interval 25735 25937 2833 n (260669047731423 / 25667500000000 : ℝ) (by norm_num) hl hh
    (cp2833.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound229 (n : ℕ) (hl : 25938 ≤ n) (hh : n ≤ 26143) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 4 1
  norm_num at hs
  have ht := log_lower (x := (25938:ℝ)) (b := 25920) (by norm_num) (by norm_num)
  have hq : (292809407966761 / 28810000000000 : ℝ) ≤ Real.log (25938:ℝ) := by linarith
  exact interval 25938 26143 2853 n (292809407966761 / 28810000000000 : ℝ) (by norm_num) hl hh
    (cp2853.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound230 (n : ℕ) (hl : 26144 ≤ n) (hh : n ≤ 26349) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 4 1
  norm_num at hs
  have ht := log_lower (x := (26144:ℝ)) (b := 25920) (by norm_num) (by norm_num)
  have hq : (165488270309587 / 16270000000000 : ℝ) ≤ Real.log (26144:ℝ) := by linarith
  exact interval 26144 26349 2873 n (165488270309587 / 16270000000000 : ℝ) (by norm_num) hl hh
    (cp2873.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound231 (n : ℕ) (hl : 26350 ≤ n) (hh : n ≤ 26573) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 8 0
  norm_num at hs
  have ht := log_lower (x := (26350:ℝ)) (b := 26244) (by norm_num) (by norm_num)
  have hq : (1338415208030871 / 131485000000000 : ℝ) ≤ Real.log (26350:ℝ) := by linarith
  exact interval 26350 26573 2895 n (1338415208030871 / 131485000000000 : ℝ) (by norm_num) hl hh
    (cp2895.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound232 (n : ℕ) (hl : 26574 ≤ n) (hh : n ≤ 26791) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 8 0
  norm_num at hs
  have ht := log_lower (x := (26574:ℝ)) (b := 26244) (by norm_num) (by norm_num)
  have hq : (448411105308429 / 44015000000000 : ℝ) ≤ Real.log (26574:ℝ) := by linarith
  exact interval 26574 26791 2916 n (448411105308429 / 44015000000000 : ℝ) (by norm_num) hl hh
    (cp2916.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound233 (n : ℕ) (hl : 26792 ≤ n) (hh : n ≤ 27026) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 8 0
  norm_num at hs
  have ht := log_lower (x := (26792:ℝ)) (b := 26244) (by norm_num) (by norm_num)
  have hq : (675934397964837 / 66295000000000 : ℝ) ≤ Real.log (26792:ℝ) := by linarith
  exact interval 26792 27026 2939 n (675934397964837 / 66295000000000 : ℝ) (by norm_num) hl hh
    (cp2939.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound234 (n : ℕ) (hl : 27027 ≤ n) (hh : n ≤ 27273) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 3
  norm_num at hs
  have ht := log_lower (x := (27027:ℝ)) (b := 27000) (by norm_num) (by norm_num)
  have hq : (204193878787433 / 20010000000000 : ℝ) ≤ Real.log (27027:ℝ) := by linarith
  exact interval 27027 27273 2963 n (204193878787433 / 20010000000000 : ℝ) (by norm_num) hl hh
    (cp2963.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound235 (n : ℕ) (hl : 27274 ≤ n) (hh : n ≤ 27502) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 3
  norm_num at hs
  have ht := log_lower (x := (27274:ℝ)) (b := 27000) (by norm_num) (by norm_num)
  have hq : (2771688799927321 / 271370000000000 : ℝ) ≤ Real.log (27274:ℝ) := by linarith
  exact interval 27274 27502 2985 n (2771688799927321 / 271370000000000 : ℝ) (by norm_num) hl hh
    (cp2985.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound236 (n : ℕ) (hl : 27503 ≤ n) (hh : n ≤ 27703) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 3 3
  norm_num at hs
  have ht := log_lower (x := (27503:ℝ)) (b := 27000) (by norm_num) (by norm_num)
  have hq : (5571323825862799 / 545030000000000 : ℝ) ≤ Real.log (27503:ℝ) := by linarith
  exact interval 27503 27703 3004 n (5571323825862799 / 545030000000000 : ℝ) (by norm_num) hl hh
    (cp3004.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound237 (n : ℕ) (hl : 27704 ≤ n) (hh : n ≤ 27891) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 3 0
  norm_num at hs
  have ht := log_lower (x := (27704:ℝ)) (b := 27648) (by norm_num) (by norm_num)
  have hq : (141553497354703 / 13838000000000 : ℝ) ≤ Real.log (27704:ℝ) := by linarith
  exact interval 27704 27891 3022 n (141553497354703 / 13838000000000 : ℝ) (by norm_num) hl hh
    (cp3022.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound238 (n : ℕ) (hl : 27892 ≤ n) (hh : n ≤ 28105) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 3 0
  norm_num at hs
  have ht := log_lower (x := (27892:ℝ)) (b := 27648) (by norm_num) (by norm_num)
  have hq : (56851272344849 / 5554000000000 : ℝ) ≤ Real.log (27892:ℝ) := by linarith
  exact interval 27892 28105 3043 n (56851272344849 / 5554000000000 : ℝ) (by norm_num) hl hh
    (cp3043.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound239 (n : ℕ) (hl : 28106 ≤ n) (hh : n ≤ 28341) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 3 0
  norm_num at hs
  have ht := log_lower (x := (28106:ℝ)) (b := 27648) (by norm_num) (by norm_num)
  have hq : (571129367503549 / 55754000000000 : ℝ) ≤ Real.log (28106:ℝ) := by linarith
  exact interval 28106 28341 3066 n (571129367503549 / 55754000000000 : ℝ) (by norm_num) hl hh
    (cp3066.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound240 (n : ℕ) (hl : 28342 ≤ n) (hh : n ≤ 28542) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 5
  norm_num at hs
  have ht := log_lower (x := (28342:ℝ)) (b := 28125) (by norm_num) (by norm_num)
  have hq : (1157810666317359 / 112934000000000 : ℝ) ≤ Real.log (28342:ℝ) := by linarith
  exact interval 28342 28542 3085 n (1157810666317359 / 112934000000000 : ℝ) (by norm_num) hl hh
    (cp3085.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound241 (n : ℕ) (hl : 28543 ≤ n) (hh : n ≤ 28740) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 5
  norm_num at hs
  have ht := log_lower (x := (28543:ℝ)) (b := 28125) (by norm_num) (by norm_num)
  have hq : (290683230200259 / 28334000000000 : ℝ) ≤ Real.log (28543:ℝ) := by linarith
  exact interval 28543 28740 3104 n (290683230200259 / 28334000000000 : ℝ) (by norm_num) hl hh
    (cp3104.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound242 (n : ℕ) (hl : 28741 ≤ n) (hh : n ≤ 29002) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 2 5
  norm_num at hs
  have ht := log_lower (x := (28741:ℝ)) (b := 28125) (by norm_num) (by norm_num)
  have hq : (583790854399941 / 56866000000000 : ℝ) ≤ Real.log (28741:ℝ) := by linarith
  exact interval 28741 29002 3130 n (583790854399941 / 56866000000000 : ℝ) (by norm_num) hl hh
    (cp3130.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound243 (n : ℕ) (hl : 29003 ≤ n) (hh : n ≤ 29244) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 2 2
  norm_num at hs
  have ht := log_lower (x := (29003:ℝ)) (b := 28800) (by norm_num) (by norm_num)
  have hq : (5939347567538511 / 578030000000000 : ℝ) ≤ Real.log (29003:ℝ) := by linarith
  exact interval 29003 29244 3153 n (5939347567538511 / 578030000000000 : ℝ) (by norm_num) hl hh
    (cp3153.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound244 (n : ℕ) (hl : 29245 ≤ n) (hh : n ≤ 29512) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 1
  norm_num at hs
  have ht := log_lower (x := (29245:ℝ)) (b := 29160) (by norm_num) (by norm_num)
  have hq : (600605708723201 / 58405000000000 : ℝ) ≤ Real.log (29245:ℝ) := by linarith
  exact interval 29245 29512 3179 n (600605708723201 / 58405000000000 : ℝ) (by norm_num) hl hh
    (cp3179.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound245 (n : ℕ) (hl : 29513 ≤ n) (hh : n ≤ 29773) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 1
  norm_num at hs
  have ht := log_lower (x := (29513:ℝ)) (b := 29160) (by norm_num) (by norm_num)
  have hq : (3019484484882833 / 293365000000000 : ℝ) ≤ Real.log (29513:ℝ) := by linarith
  exact interval 29513 29773 3204 n (3019484484882833 / 293365000000000 : ℝ) (by norm_num) hl hh
    (cp3204.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound246 (n : ℕ) (hl : 29774 ≤ n) (hh : n ≤ 30015) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 6 1
  norm_num at hs
  have ht := log_lower (x := (29774:ℝ)) (b := 29160) (by norm_num) (by norm_num)
  have hq : (1517755303394107 / 147335000000000 : ℝ) ≤ Real.log (29774:ℝ) := by linarith
  exact interval 29774 30015 3227 n (1517755303394107 / 147335000000000 : ℝ) (by norm_num) hl hh
    (cp3227.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound247 (n : ℕ) (hl : 30016 ≤ n) (hh : n ≤ 30227) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 1 4
  norm_num at hs
  have ht := log_lower (x := (30016:ℝ)) (b := 30000) (by norm_num) (by norm_num)
  have hq : (386708814235339 / 37510000000000 : ℝ) ≤ Real.log (30016:ℝ) := by linarith
  exact interval 30016 30227 3247 n (386708814235339 / 37510000000000 : ℝ) (by norm_num) hl hh
    (cp3247.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound248 (n : ℕ) (hl : 30228 ≤ n) (hh : n ≤ 30455) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 1 4
  norm_num at hs
  have ht := log_lower (x := (30228:ℝ)) (b := 30000) (by norm_num) (by norm_num)
  have hq : (517786333950191 / 50190000000000 : ℝ) ≤ Real.log (30228:ℝ) := by linarith
  exact interval 30228 30455 3269 n (517786333950191 / 50190000000000 : ℝ) (by norm_num) hl hh
    (cp3269.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound249 (n : ℕ) (hl : 30456 ≤ n) (hh : n ≤ 30657) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 5 3
  norm_num at hs
  have ht := log_lower (x := (30456:ℝ)) (b := 30375) (by norm_num) (by norm_num)
  have hq : (38766763798647 / 3755000000000 : ℝ) ≤ Real.log (30456:ℝ) := by linarith
  exact interval 30456 30657 3288 n (38766763798647 / 3755000000000 : ℝ) (by norm_num) hl hh
    (cp3288.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound250 (n : ℕ) (hl : 30658 ≤ n) (hh : n ≤ 30847) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 5 3
  norm_num at hs
  have ht := log_lower (x := (30658:ℝ)) (b := 30375) (by norm_num) (by norm_num)
  have hq : (3152552456621601 / 305165000000000 : ℝ) ≤ Real.log (30658:ℝ) := by linarith
  exact interval 30658 30847 3306 n (3152552456621601 / 305165000000000 : ℝ) (by norm_num) hl hh
    (cp3306.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound251 (n : ℕ) (hl : 30848 ≤ n) (hh : n ≤ 31044) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 1 1
  norm_num at hs
  have ht := log_lower (x := (30848:ℝ)) (b := 30720) (by norm_num) (by norm_num)
  have hq : (49720138775521 / 4810000000000 : ℝ) ≤ Real.log (30848:ℝ) := by linarith
  exact interval 30848 31044 3325 n (49720138775521 / 4810000000000 : ℝ) (by norm_num) hl hh
    (cp3325.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound252 (n : ℕ) (hl : 31045 ≤ n) (hh : n ≤ 31243) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 1 1
  norm_num at hs
  have ht := log_lower (x := (31045:ℝ)) (b := 30720) (by norm_num) (by norm_num)
  have hq : (1277694624311873 / 123530000000000 : ℝ) ≤ Real.log (31045:ℝ) := by linarith
  exact interval 31045 31243 3344 n (1277694624311873 / 123530000000000 : ℝ) (by norm_num) hl hh
    (cp3344.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound253 (n : ℕ) (hl : 31244 ≤ n) (hh : n ≤ 31470) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 5 0
  norm_num at hs
  have ht := log_lower (x := (31244:ℝ)) (b := 31104) (by norm_num) (by norm_num)
  have hq : (806594721998001 / 77935000000000 : ℝ) ≤ Real.log (31244:ℝ) := by linarith
  exact interval 31244 31470 3366 n (806594721998001 / 77935000000000 : ℝ) (by norm_num) hl hh
    (cp3366.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound254 (n : ℕ) (hl : 31471 ≤ n) (hh : n ≤ 31682) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 6
  norm_num at hs
  have ht := log_lower (x := (31471:ℝ)) (b := 31250) (by norm_num) (by norm_num)
  have hq : (6495902160798061 / 627210000000000 : ℝ) ≤ Real.log (31471:ℝ) := by linarith
  exact interval 31471 31682 3386 n (6495902160798061 / 627210000000000 : ℝ) (by norm_num) hl hh
    (cp3386.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound255 (n : ℕ) (hl : 31683 ≤ n) (hh : n ≤ 31901) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 6
  norm_num at hs
  have ht := log_lower (x := (31683:ℝ)) (b := 31250) (by norm_num) (by norm_num)
  have hq : (6522083683064753 / 629330000000000 : ℝ) ≤ Real.log (31683:ℝ) := by linarith
  exact interval 31683 31901 3407 n (6522083683064753 / 629330000000000 : ℝ) (by norm_num) hl hh
    (cp3407.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound256 (n : ℕ) (hl : 31902 ≤ n) (hh : n ≤ 32103) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 0 6
  norm_num at hs
  have ht := log_lower (x := (31902:ℝ)) (b := 31250) (by norm_num) (by norm_num)
  have hq : (409320605597327 / 39470000000000 : ℝ) ≤ Real.log (31902:ℝ) := by linarith
  exact interval 31902 32103 3426 n (409320605597327 / 39470000000000 : ℝ) (by norm_num) hl hh
    (cp3426.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound257 (n : ℕ) (hl : 32104 ≤ n) (hh : n ≤ 32302) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 0 3
  norm_num at hs
  have ht := log_lower (x := (32104:ℝ)) (b := 32000) (by norm_num) (by norm_num)
  have hq : (831487848197309 / 80130000000000 : ℝ) ≤ Real.log (32104:ℝ) := by linarith
  exact interval 32104 32302 3445 n (831487848197309 / 80130000000000 : ℝ) (by norm_num) hl hh
    (cp3445.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound258 (n : ℕ) (hl : 32303 ≤ n) (hh : n ≤ 32502) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 0 3
  norm_num at hs
  have ht := log_lower (x := (32303:ℝ)) (b := 32000) (by norm_num) (by norm_num)
  have hq : (6676526033025279 / 643030000000000 : ℝ) ≤ Real.log (32303:ℝ) := by linarith
  exact interval 32303 32502 3464 n (6676526033025279 / 643030000000000 : ℝ) (by norm_num) hl hh
    (cp3464.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound259 (n : ℕ) (hl : 32503 ≤ n) (hh : n ≤ 32749) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 4 2
  norm_num at hs
  have ht := log_lower (x := (32503:ℝ)) (b := 32400) (by norm_num) (by norm_num)
  have hq : (3371414784290597 / 324515000000000 : ℝ) ≤ Real.log (32503:ℝ) := by linarith
  exact interval 32503 32749 3488 n (3371414784290597 / 324515000000000 : ℝ) (by norm_num) hl hh
    (cp3488.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound260 (n : ℕ) (hl : 32750 ≤ n) (hh : n ≤ 33001) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 4 2
  norm_num at hs
  have ht := log_lower (x := (32750:ℝ)) (b := 32400) (by norm_num) (by norm_num)
  have hq : (67734227754197 / 6515000000000 : ℝ) ≤ Real.log (32750:ℝ) := by linarith
  exact interval 32750 33001 3512 n (67734227754197 / 6515000000000 : ℝ) (by norm_num) hl hh
    (cp3512.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound261 (n : ℕ) (hl : 33002 ≤ n) (hh : n ≤ 33272) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 1
  norm_num at hs
  have ht := log_lower (x := (33002:ℝ)) (b := 32805) (by norm_num) (by norm_num)
  have hq : (6846773116492821 / 658070000000000 : ℝ) ≤ Real.log (33002:ℝ) := by linarith
  exact interval 33002 33272 3538 n (6846773116492821 / 658070000000000 : ℝ) (by norm_num) hl hh
    (cp3538.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound262 (n : ℕ) (hl : 33273 ≤ n) (hh : n ≤ 33527) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 1
  norm_num at hs
  have ht := log_lower (x := (33273:ℝ)) (b := 32805) (by norm_num) (by norm_num)
  have hq : (382242922647213 / 36710000000000 : ℝ) ≤ Real.log (33273:ℝ) := by linarith
  exact interval 33273 33527 3562 n (382242922647213 / 36710000000000 : ℝ) (by norm_num) hl hh
    (cp3562.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound263 (n : ℕ) (hl : 33528 ≤ n) (hh : n ≤ 33799) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 8 1
  norm_num at hs
  have ht := log_lower (x := (33528:ℝ)) (b := 32805) (by norm_num) (by norm_num)
  have hq : (2303996121670533 / 221110000000000 : ℝ) ≤ Real.log (33528:ℝ) := by linarith
  exact interval 33528 33799 3588 n (2303996121670533 / 221110000000000 : ℝ) (by norm_num) hl hh
    (cp3588.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound264 (n : ℕ) (hl : 33800 ≤ n) (hh : n ≤ 34130) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 4
  norm_num at hs
  have ht := log_lower (x := (33800:ℝ)) (b := 33750) (by norm_num) (by norm_num)
  have hq : (2817703984789 / 270200000000 : ℝ) ≤ Real.log (33800:ℝ) := by linarith
  exact interval 33800 34130 3620 n (2817703984789 / 270200000000 : ℝ) (by norm_num) hl hh
    (cp3620.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound265 (n : ℕ) (hl : 34131 ≤ n) (hh : n ≤ 34420) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 4
  norm_num at hs
  have ht := log_lower (x := (34131:ℝ)) (b := 33750) (by norm_num) (by norm_num)
  have hq : (47235949714153 / 4525400000000 : ℝ) ≤ Real.log (34131:ℝ) := by linarith
  exact interval 34131 34420 3647 n (47235949714153 / 4525400000000 : ℝ) (by norm_num) hl hh
    (cp3647.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound266 (n : ℕ) (hl : 34421 ≤ n) (hh : n ≤ 34734) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 3 4
  norm_num at hs
  have ht := log_lower (x := (34421:ℝ)) (b := 33750) (by norm_num) (by norm_num)
  have hq : (142428599812769 / 13634200000000 : ℝ) ≤ Real.log (34421:ℝ) := by linarith
  exact interval 34421 34734 3677 n (142428599812769 / 13634200000000 : ℝ) (by norm_num) hl hh
    (cp3677.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound267 (n : ℕ) (hl : 34735 ≤ n) (hh : n ≤ 35070) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 3 1
  norm_num at hs
  have ht := log_lower (x := (34735:ℝ)) (b := 34560) (by norm_num) (by norm_num)
  have hq : (724514086598759 / 69295000000000 : ℝ) ≤ Real.log (34735:ℝ) := by linarith
  exact interval 34735 35070 3709 n (724514086598759 / 69295000000000 : ℝ) (by norm_num) hl hh
    (cp3709.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound268 (n : ℕ) (hl : 35071 ≤ n) (hh : n ≤ 35380) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 7 0
  norm_num at hs
  have ht := log_lower (x := (35071:ℝ)) (b := 34992) (by norm_num) (by norm_num)
  have hq : (7332183929576641 / 700630000000000 : ℝ) ≤ Real.log (35071:ℝ) := by linarith
  exact interval 35071 35380 3738 n (7332183929576641 / 700630000000000 : ℝ) (by norm_num) hl hh
    (cp3738.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound269 (n : ℕ) (hl : 35381 ≤ n) (hh : n ≤ 35697) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 7 0
  norm_num at hs
  have ht := log_lower (x := (35381:ℝ)) (b := 34992) (by norm_num) (by norm_num)
  have hq : (7370818841272811 / 703730000000000 : ℝ) ≤ Real.log (35381:ℝ) := by linarith
  exact interval 35381 35697 3768 n (7370818841272811 / 703730000000000 : ℝ) (by norm_num) hl hh
    (cp3768.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound270 (n : ℕ) (hl : 35698 ≤ n) (hh : n ≤ 35987) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 7 0
  norm_num at hs
  have ht := log_lower (x := (35698:ℝ)) (b := 34992) (by norm_num) (by norm_num)
  have hq : (741032615420083 / 70690000000000 : ℝ) ≤ Real.log (35698:ℝ) := by linarith
  exact interval 35698 35987 3795 n (741032615420083 / 70690000000000 : ℝ) (by norm_num) hl hh
    (cp3795.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound271 (n : ℕ) (hl : 35988 ≤ n) (hh : n ≤ 36274) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 7 0
  norm_num at hs
  have ht := log_lower (x := (35988:ℝ)) (b := 34992) (by norm_num) (by norm_num)
  have hq : (124107808182481 / 11830000000000 : ℝ) ≤ Real.log (35988:ℝ) := by linarith
  exact interval 35988 36274 3822 n (124107808182481 / 11830000000000 : ℝ) (by norm_num) hl hh
    (cp3822.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound272 (n : ℕ) (hl : 36275 ≤ n) (hh : n ≤ 36561) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 2 3
  norm_num at hs
  have ht := log_lower (x := (36275:ℝ)) (b := 36000) (by norm_num) (by norm_num)
  have hq : (151761368783607 / 14455000000000 : ℝ) ≤ Real.log (36275:ℝ) := by linarith
  exact interval 36275 36561 3849 n (151761368783607 / 14455000000000 : ℝ) (by norm_num) hl hh
    (cp3849.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound273 (n : ℕ) (hl : 36562 ≤ n) (hh : n ≤ 36848) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 2
  norm_num at hs
  have ht := log_lower (x := (36562:ℝ)) (b := 36450) (by norm_num) (by norm_num)
  have hq : (1917799765203827 / 182530000000000 : ℝ) ≤ Real.log (36562:ℝ) := by linarith
  exact interval 36562 36848 3876 n (1917799765203827 / 182530000000000 : ℝ) (by norm_num) hl hh
    (cp3876.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound274 (n : ℕ) (hl : 36849 ≤ n) (hh : n ≤ 37173) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 6 2
  norm_num at hs
  have ht := log_lower (x := (36849:ℝ)) (b := 36450) (by norm_num) (by norm_num)
  have hq : (2569028223482447 / 244330000000000 : ℝ) ≤ Real.log (36849:ℝ) := by linarith
  exact interval 36849 37173 3907 n (2569028223482447 / 244330000000000 : ℝ) (by norm_num) hl hh
    (cp3907.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound275 (n : ℕ) (hl : 37174 ≤ n) (hh : n ≤ 37503) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 2 0
  norm_num at hs
  have ht := log_lower (x := (37174:ℝ)) (b := 36864) (by norm_num) (by norm_num)
  have hq : (1947822211131357 / 185095000000000 : ℝ) ≤ Real.log (37174:ℝ) := by linarith
  exact interval 37174 37503 3938 n (1947822211131357 / 185095000000000 : ℝ) (by norm_num) hl hh
    (cp3938.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound276 (n : ℕ) (hl : 37504 ≤ n) (hh : n ≤ 37833) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 5
  norm_num at hs
  have ht := log_lower (x := (37504:ℝ)) (b := 37500) (by norm_num) (by norm_num)
  have hq : (987446680224803 / 93755000000000 : ℝ) ≤ Real.log (37504:ℝ) := by linarith
  exact interval 37504 37833 3969 n (987446680224803 / 93755000000000 : ℝ) (by norm_num) hl hh
    (cp3969.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound277 (n : ℕ) (hl : 37834 ≤ n) (hh : n ≤ 38173) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 5
  norm_num at hs
  have ht := log_lower (x := (37834:ℝ)) (b := 37500) (by norm_num) (by norm_num)
  have hq : (1985232339823351 / 188335000000000 : ℝ) ≤ Real.log (37834:ℝ) := by linarith
  exact interval 37834 38173 4001 n (1985232339823351 / 188335000000000 : ℝ) (by norm_num) hl hh
    (cp4001.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound278 (n : ℕ) (hl : 38174 ≤ n) (hh : n ≤ 38467) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 1 5
  norm_num at hs
  have ht := log_lower (x := (38174:ℝ)) (b := 37500) (by norm_num) (by norm_num)
  have hq : (1995884621602361 / 189185000000000 : ℝ) ≤ Real.log (38174:ℝ) := by linarith
  exact interval 38174 38467 4028 n (1995884621602361 / 189185000000000 : ℝ) (by norm_num) hl hh
    (cp4028.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound279 (n : ℕ) (hl : 38468 ≤ n) (hh : n ≤ 38784) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 1 2
  norm_num at hs
  have ht := log_lower (x := (38468:ℝ)) (b := 38400) (by norm_num) (by norm_num)
  have hq : (1014425266719343 / 96085000000000 : ℝ) ≤ Real.log (38468:ℝ) := by linarith
  exact interval 38468 38784 4058 n (1014425266719343 / 96085000000000 : ℝ) (by norm_num) hl hh
    (cp4058.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound280 (n : ℕ) (hl : 38785 ≤ n) (hh : n ≤ 39095) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 1 2
  norm_num at hs
  have ht := log_lower (x := (38785:ℝ)) (b := 38400) (by norm_num) (by norm_num)
  have hq : (815520406012723 / 77185000000000 : ℝ) ≤ Real.log (38785:ℝ) := by linarith
  exact interval 38785 39095 4087 n (815520406012723 / 77185000000000 : ℝ) (by norm_num) hl hh
    (cp4087.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound281 (n : ℕ) (hl : 39096 ≤ n) (hh : n ≤ 39386) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 5 1
  norm_num at hs
  have ht := log_lower (x := (39096:ℝ)) (b := 38880) (by norm_num) (by norm_num)
  have hq : (38171329275243 / 3610000000000 : ℝ) ≤ Real.log (39096:ℝ) := by linarith
  exact interval 39096 39386 4114 n (38171329275243 / 3610000000000 : ℝ) (by norm_num) hl hh
    (cp4114.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound282 (n : ℕ) (hl : 39387 ≤ n) (hh : n ≤ 39733) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 9 0
  norm_num at hs
  have ht := log_lower (x := (39387:ℝ)) (b := 39366) (by norm_num) (by norm_num)
  have hq : (347208559123471 / 32813750000000 : ℝ) ≤ Real.log (39387:ℝ) := by linarith
  exact interval 39387 39733 4147 n (347208559123471 / 32813750000000 : ℝ) (by norm_num) hl hh
    (cp4147.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound283 (n : ℕ) (hl : 39734 ≤ n) (hh : n ≤ 40057) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 9 0
  norm_num at hs
  have ht := log_lower (x := (39734:ℝ)) (b := 39366) (by norm_num) (by norm_num)
  have hq : (10470825376811 / 988750000000 : ℝ) ≤ Real.log (39734:ℝ) := by linarith
  exact interval 39734 40057 4177 n (10470825376811 / 988750000000 : ℝ) (by norm_num) hl hh
    (cp4177.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound284 (n : ℕ) (hl : 40058 ≤ n) (hh : n ≤ 40388) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 0 4
  norm_num at hs
  have ht := log_lower (x := (40058:ℝ)) (b := 40000) (by norm_num) (by norm_num)
  have hq : (424230691647199 / 40029000000000 : ℝ) ≤ Real.log (40058:ℝ) := by linarith
  exact interval 40058 40388 4208 n (424230691647199 / 40029000000000 : ℝ) (by norm_num) hl hh
    (cp4208.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound285 (n : ℕ) (hl : 40389 ≤ n) (hh : n ≤ 40692) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 0 4
  norm_num at hs
  have ht := log_lower (x := (40389:ℝ)) (b := 40000) (by norm_num) (by norm_num)
  have hq : (852630869390359 / 80389000000000 : ℝ) ≤ Real.log (40389:ℝ) := by linarith
  exact interval 40389 40692 4236 n (852630869390359 / 80389000000000 : ℝ) (by norm_num) hl hh
    (cp4236.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound286 (n : ℕ) (hl : 40693 ≤ n) (hh : n ≤ 40964) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 4 3
  norm_num at hs
  have ht := log_lower (x := (40693:ℝ)) (b := 40500) (by norm_num) (by norm_num)
  have hq : (1723534370842079 / 162386000000000 : ℝ) ≤ Real.log (40693:ℝ) := by linarith
  exact interval 40693 40964 4261 n (1723534370842079 / 162386000000000 : ℝ) (by norm_num) hl hh
    (cp4261.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound287 (n : ℕ) (hl : 40965 ≤ n) (hh : n ≤ 41262) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 1
  norm_num at hs
  have ht := log_lower (x := (40965:ℝ)) (b := 40960) (by norm_num) (by norm_num)
  have hq : (174016455332837 / 16385000000000 : ℝ) ≤ Real.log (40965:ℝ) := by linarith
  exact interval 40965 41262 4289 n (174016455332837 / 16385000000000 : ℝ) (by norm_num) hl hh
    (cp4289.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound288 (n : ℕ) (hl : 41263 ≤ n) (hh : n ≤ 41601) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 0 1
  norm_num at hs
  have ht := log_lower (x := (41263:ℝ)) (b := 40960) (by norm_num) (by norm_num)
  have hq : (4369215706692663 / 411115000000000 : ℝ) ≤ Real.log (41263:ℝ) := by linarith
  exact interval 41263 41601 4321 n (4369215706692663 / 411115000000000 : ℝ) (by norm_num) hl hh
    (cp4321.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound289 (n : ℕ) (hl : 41602 ≤ n) (hh : n ≤ 41906) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 4 0
  norm_num at hs
  have ht := log_lower (x := (41602:ℝ)) (b := 41472) (by norm_num) (by norm_num)
  have hq : (4417835243627879 / 415370000000000 : ℝ) ≤ Real.log (41602:ℝ) := by linarith
  exact interval 41602 41906 4349 n (4417835243627879 / 415370000000000 : ℝ) (by norm_num) hl hh
    (cp4349.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound290 (n : ℕ) (hl : 41907 ≤ n) (hh : n ≤ 42246) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 4 0
  norm_num at hs
  have ht := log_lower (x := (41907:ℝ)) (b := 41472) (by norm_num) (by norm_num)
  have hq : (2958066815758231 / 277930000000000 : ℝ) ≤ Real.log (41907:ℝ) := by linarith
  exact interval 41907 42246 4381 n (2958066815758231 / 277930000000000 : ℝ) (by norm_num) hl hh
    (cp4381.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound291 (n : ℕ) (hl : 42247 ≤ n) (hh : n ≤ 42629) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 4 0
  norm_num at hs
  have ht := log_lower (x := (42247:ℝ)) (b := 41472) (by norm_num) (by norm_num)
  have hq : (8917151878115473 / 837190000000000 : ℝ) ≤ Real.log (42247:ℝ) := by linarith
  exact interval 42247 42629 4417 n (8917151878115473 / 837190000000000 : ℝ) (by norm_num) hl hh
    (cp4417.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound292 (n : ℕ) (hl : 42630 ≤ n) (hh : n ≤ 43036) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 4 0
  norm_num at hs
  have ht := log_lower (x := (42630:ℝ)) (b := 41472) (by norm_num) (by norm_num)
  have hq : (1494255900280039 / 140170000000000 : ℝ) ≤ Real.log (42630:ℝ) := by linarith
  exact interval 42630 43036 4455 n (1494255900280039 / 140170000000000 : ℝ) (by norm_num) hl hh
    (cp4455.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound293 (n : ℕ) (hl : 43037 ≤ n) (hh : n ≤ 43494) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 4 0
  norm_num at hs
  have ht := log_lower (x := (43037:ℝ)) (b := 41472) (by norm_num) (by norm_num)
  have hq : (9016950790951403 / 845090000000000 : ℝ) ≤ Real.log (43037:ℝ) := by linarith
  exact interval 43037 43494 4498 n (9016950790951403 / 845090000000000 : ℝ) (by norm_num) hl hh
    (cp4498.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound294 (n : ℕ) (hl : 43495 ≤ n) (hh : n ≤ 43881) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 3 2
  norm_num at hs
  have ht := log_lower (x := (43495:ℝ)) (b := 43200) (by norm_num) (by norm_num)
  have hq : (1851874770889741 / 173390000000000 : ℝ) ≤ Real.log (43495:ℝ) := by linarith
  exact interval 43495 43881 4533 n (1851874770889741 / 173390000000000 : ℝ) (by norm_num) hl hh
    (cp4533.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound295 (n : ℕ) (hl : 43882 ≤ n) (hh : n ≤ 44241) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 1
  norm_num at hs
  have ht := log_lower (x := (43882:ℝ)) (b := 43740) (by norm_num) (by norm_num)
  have hq : (1170767868520841 / 109527500000000 : ℝ) ≤ Real.log (43882:ℝ) := by linarith
  exact interval 43882 44241 4566 n (1170767868520841 / 109527500000000 : ℝ) (by norm_num) hl hh
    (cp4566.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound296 (n : ℕ) (hl : 44242 ≤ n) (hh : n ≤ 44637) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 1
  norm_num at hs
  have ht := log_lower (x := (44242:ℝ)) (b := 43740) (by norm_num) (by norm_num)
  have hq : (1176476576752421 / 109977500000000 : ℝ) ≤ Real.log (44242:ℝ) := by linarith
  exact interval 44242 44637 4603 n (1176476576752421 / 109977500000000 : ℝ) (by norm_num) hl hh
    (cp4603.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound297 (n : ℕ) (hl : 44638 ≤ n) (hh : n ≤ 45027) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 7 1
  norm_num at hs
  have ht := log_lower (x := (44638:ℝ)) (b := 43740) (by norm_num) (by norm_num)
  have hq : (1182756155807159 / 110472500000000 : ℝ) ≤ Real.log (44638:ℝ) := by linarith
  exact interval 44638 45027 4639 n (1182756155807159 / 110472500000000 : ℝ) (by norm_num) hl hh
    (cp4639.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound298 (n : ℕ) (hl : 45028 ≤ n) (hh : n ≤ 45437) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 4
  norm_num at hs
  have ht := log_lower (x := (45028:ℝ)) (b := 45000) (by norm_num) (by norm_num)
  have hq : (2411634006841197 / 225070000000000 : ℝ) ≤ Real.log (45028:ℝ) := by linarith
  exact interval 45028 45437 4677 n (2411634006841197 / 225070000000000 : ℝ) (by norm_num) hl hh
    (cp4677.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound299 (n : ℕ) (hl : 45438 ≤ n) (hh : n ≤ 45829) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 4
  norm_num at hs
  have ht := log_lower (x := (45438:ℝ)) (b := 45000) (by norm_num) (by norm_num)
  have hq : (1616444190034983 / 150730000000000 : ℝ) ≤ Real.log (45438:ℝ) := by linarith
  exact interval 45438 45829 4713 n (1616444190034983 / 150730000000000 : ℝ) (by norm_num) hl hh
    (cp4713.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound300 (n : ℕ) (hl : 45830 ≤ n) (hh : n ≤ 46201) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 2 4
  norm_num at hs
  have ht := log_lower (x := (45830:ℝ)) (b := 45000) (by norm_num) (by norm_num)
  have hq : (974850565785693 / 90830000000000 : ℝ) ≤ Real.log (45830:ℝ) := by linarith
  exact interval 45830 46201 4747 n (974850565785693 / 90830000000000 : ℝ) (by norm_num) hl hh
    (cp4747.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound301 (n : ℕ) (hl : 46202 ≤ n) (hh : n ≤ 46560) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 2 1
  norm_num at hs
  have ht := log_lower (x := (46202:ℝ)) (b := 46080) (by norm_num) (by norm_num)
  have hq : (4955902543810143 / 461410000000000 : ℝ) ≤ Real.log (46202:ℝ) := by linarith
  exact interval 46202 46560 4780 n (4955902543810143 / 461410000000000 : ℝ) (by norm_num) hl hh
    (cp4780.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound302 (n : ℕ) (hl : 46561 ≤ n) (hh : n ≤ 46900) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 2 1
  norm_num at hs
  have ht := log_lower (x := (46561:ℝ)) (b := 46080) (by norm_num) (by norm_num)
  have hq : (9957534989729643 / 926410000000000 : ℝ) ≤ Real.log (46561:ℝ) := by linarith
  exact interval 46561 46900 4811 n (9957534989729643 / 926410000000000 : ℝ) (by norm_num) hl hh
    (cp4811.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound303 (n : ℕ) (hl : 46901 ≤ n) (hh : n ≤ 47276) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 6
  norm_num at hs
  have ht := log_lower (x := (46901:ℝ)) (b := 46875) (by norm_num) (by norm_num)
  have hq : (630397102468403 / 58610000000000 : ℝ) ≤ Real.log (46901:ℝ) := by linarith
  exact interval 46901 47276 4846 n (630397102468403 / 58610000000000 : ℝ) (by norm_num) hl hh
    (cp4846.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound304 (n : ℕ) (hl : 47277 ≤ n) (hh : n ≤ 47578) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 6
  norm_num at hs
  have ht := log_lower (x := (47277:ℝ)) (b := 46875) (by norm_num) (by norm_num)
  have hq : (422263055875029 / 39230000000000 : ℝ) ≤ Real.log (47277:ℝ) := by linarith
  exact interval 47277 47578 4873 n (422263055875029 / 39230000000000 : ℝ) (by norm_num) hl hh
    (cp4873.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound305 (n : ℕ) (hl : 47579 ≤ n) (hh : n ≤ 47912) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 6
  norm_num at hs
  have ht := log_lower (x := (47579:ℝ)) (b := 46875) (by norm_num) (by norm_num)
  have hq : (5086417082541421 / 472270000000000 : ℝ) ≤ Real.log (47579:ℝ) := by linarith
  exact interval 47579 47912 4904 n (5086417082541421 / 472270000000000 : ℝ) (by norm_num) hl hh
    (cp4904.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound306 (n : ℕ) (hl : 47913 ≤ n) (hh : n ≤ 48269) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 1 6
  norm_num at hs
  have ht := log_lower (x := (47913:ℝ)) (b := 46875) (by norm_num) (by norm_num)
  have hq : (851286388824077 / 78990000000000 : ℝ) ≤ Real.log (47913:ℝ) := by linarith
  exact interval 47913 48269 4937 n (851286388824077 / 78990000000000 : ℝ) (by norm_num) hl hh
    (cp4937.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound307 (n : ℕ) (hl : 48270 ≤ n) (hh : n ≤ 48599) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 1 3
  norm_num at hs
  have ht := log_lower (x := (48270:ℝ)) (b := 48000) (by norm_num) (by norm_num)
  have hq : (2768613658127 / 256720000000 : ℝ) ≤ Real.log (48270:ℝ) := by linarith
  exact interval 48270 48599 4967 n (2768613658127 / 256720000000 : ℝ) (by norm_num) hl hh
    (cp4967.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound308 (n : ℕ) (hl : 48600 ≤ n) (hh : n ≤ 48947) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 5 2
  norm_num at hs
  have ht := log_lower (x := (48600:ℝ)) (b := 48600) (by norm_num) (by norm_num)
  have hq : (1348922351 / 125000000 : ℝ) ≤ Real.log (48600:ℝ) := by linarith
  exact interval 48600 48947 4999 n (1348922351 / 125000000 : ℝ) (by norm_num) hl hh
    (cp4999.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound309 (n : ℕ) (hl : 48948 ≤ n) (hh : n ≤ 49296) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 5 2
  norm_num at hs
  have ht := log_lower (x := (48948:ℝ)) (b := 48600) (by norm_num) (by norm_num)
  have hq : (10972639791279 / 1016125000000 : ℝ) ≤ Real.log (48948:ℝ) := by linarith
  exact interval 48948 49296 5031 n (10972639791279 / 1016125000000 : ℝ) (by norm_num) hl hh
    (cp5031.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound310 (n : ℕ) (hl : 49297 ≤ n) (hh : n ≤ 49675) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 1 0
  norm_num at hs
  have ht := log_lower (x := (49297:ℝ)) (b := 49152) (by norm_num) (by norm_num)
  have hq : (10638023357375023 / 984490000000000 : ℝ) ≤ Real.log (49297:ℝ) := by linarith
  exact interval 49297 49675 5066 n (10638023357375023 / 984490000000000 : ℝ) (by norm_num) hl hh
    (cp5066.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound311 (n : ℕ) (hl : 49676 ≤ n) (hh : n ≤ 50067) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 1 0
  norm_num at hs
  have ht := log_lower (x := (49676:ℝ)) (b := 49152) (by norm_num) (by norm_num)
  have hq : (2671636371833789 / 247070000000000 : ℝ) ≤ Real.log (49676:ℝ) := by linarith
  exact interval 49676 50067 5102 n (2671636371833789 / 247070000000000 : ℝ) (by norm_num) hl hh
    (cp5102.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound312 (n : ℕ) (hl : 50068 ≤ n) (hh : n ≤ 50470) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 0 5
  norm_num at hs
  have ht := log_lower (x := (50068:ℝ)) (b := 50000) (by norm_num) (by norm_num)
  have hq : (2707123932983059 / 250170000000000 : ℝ) ≤ Real.log (50068:ℝ) := by linarith
  exact interval 50068 50470 5139 n (2707123932983059 / 250170000000000 : ℝ) (by norm_num) hl hh
    (cp5139.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound313 (n : ℕ) (hl : 50471 ≤ n) (hh : n ≤ 50895) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 0 5
  norm_num at hs
  have ht := log_lower (x := (50471:ℝ)) (b := 50000) (by norm_num) (by norm_num)
  have hq : (10880159438411517 / 1004710000000000 : ℝ) ≤ Real.log (50471:ℝ) := by linarith
  exact interval 50471 50895 5178 n (10880159438411517 / 1004710000000000 : ℝ) (by norm_num) hl hh
    (cp5178.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound314 (n : ℕ) (hl : 50896 ≤ n) (hh : n ≤ 51283) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 4 4
  norm_num at hs
  have ht := log_lower (x := (50896:ℝ)) (b := 50625) (by norm_num) (by norm_num)
  have hq : (343824330544271 / 31725312500000 : ℝ) ≤ Real.log (50896:ℝ) := by linarith
  exact interval 50896 51283 5213 n (343824330544271 / 31725312500000 : ℝ) (by norm_num) hl hh
    (cp5213.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound315 (n : ℕ) (hl : 51284 ≤ n) (hh : n ≤ 51657) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 0 2
  norm_num at hs
  have ht := log_lower (x := (51284:ℝ)) (b := 51200) (by norm_num) (by norm_num)
  have hq : (2778631804732059 / 256210000000000 : ℝ) ≤ Real.log (51284:ℝ) := by linarith
  exact interval 51284 51657 5247 n (2778631804732059 / 256210000000000 : ℝ) (by norm_num) hl hh
    (cp5247.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound316 (n : ℕ) (hl : 51658 ≤ n) (hh : n ≤ 52079) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 0 2
  norm_num at hs
  have ht := log_lower (x := (51658:ℝ)) (b := 51200) (by norm_num) (by norm_num)
  have hq : (5581280944754891 / 514290000000000 : ℝ) ≤ Real.log (51658:ℝ) := by linarith
  exact interval 51658 52079 5286 n (5581280944754891 / 514290000000000 : ℝ) (by norm_num) hl hh
    (cp5286.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound317 (n : ℕ) (hl : 52080 ≤ n) (hh : n ≤ 52517) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 4 1
  norm_num at hs
  have ht := log_lower (x := (52080:ℝ)) (b := 51840) (by norm_num) (by norm_num)
  have hq : (11756530507993 / 1082500000000 : ℝ) ≤ Real.log (52080:ℝ) := by linarith
  exact interval 52080 52517 5326 n (11756530507993 / 1082500000000 : ℝ) (by norm_num) hl hh
    (cp5326.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound318 (n : ℕ) (hl : 52518 ≤ n) (hh : n ≤ 52917) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 8 0
  norm_num at hs
  have ht := log_lower (x := (52518:ℝ)) (b := 52488) (by norm_num) (by norm_num)
  have hq : (1902168156955989 / 175010000000000 : ℝ) ≤ Real.log (52518:ℝ) := by linarith
  exact interval 52518 52917 5362 n (1902168156955989 / 175010000000000 : ℝ) (by norm_num) hl hh
    (cp5362.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound319 (n : ℕ) (hl : 52918 ≤ n) (hh : n ≤ 53323) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 8 0
  norm_num at hs
  have ht := log_lower (x := (52918:ℝ)) (b := 52488) (by norm_num) (by norm_num)
  have hq : (5732241150565767 / 527030000000000 : ℝ) ≤ Real.log (52918:ℝ) := by linarith
  exact interval 52918 53323 5399 n (5732241150565767 / 527030000000000 : ℝ) (by norm_num) hl hh
    (cp5399.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound320 (n : ℕ) (hl : 53324 ≤ n) (hh : n ≤ 53759) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 8 0
  norm_num at hs
  have ht := log_lower (x := (53324:ℝ)) (b := 52488) (by norm_num) (by norm_num)
  have hq : (2879181940229517 / 264530000000000 : ℝ) ≤ Real.log (53324:ℝ) := by linarith
  exact interval 53324 53759 5439 n (2879181940229517 / 264530000000000 : ℝ) (by norm_num) hl hh
    (cp5439.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound321 (n : ℕ) (hl : 53760 ≤ n) (hh : n ≤ 54180) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 8 0
  norm_num at hs
  have ht := log_lower (x := (53760:ℝ)) (b := 52488) (by norm_num) (by norm_num)
  have hq : (482201405110803 / 44270000000000 : ℝ) ≤ Real.log (53760:ℝ) := by linarith
  exact interval 53760 54180 5477 n (482201405110803 / 44270000000000 : ℝ) (by norm_num) hl hh
    (cp5477.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound322 (n : ℕ) (hl : 54181 ≤ n) (hh : n ≤ 54608) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 3 3
  norm_num at hs
  have ht := log_lower (x := (54181:ℝ)) (b := 54000) (by norm_num) (by norm_num)
  have hq : (2947955391915929 / 270452500000000 : ℝ) ≤ Real.log (54181:ℝ) := by linarith
  exact interval 54181 54608 5516 n (2947955391915929 / 270452500000000 : ℝ) (by norm_num) hl hh
    (cp5516.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound323 (n : ℕ) (hl : 54609 ≤ n) (hh : n ≤ 55058) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 3 3
  norm_num at hs
  have ht := log_lower (x := (54609:ℝ)) (b := 54000) (by norm_num) (by norm_num)
  have hq : (987251634330727 / 90507500000000 : ℝ) ≤ Real.log (54609:ℝ) := by linarith
  exact interval 54609 55058 5557 n (987251634330727 / 90507500000000 : ℝ) (by norm_num) hl hh
    (cp5557.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound324 (n : ℕ) (hl : 55059 ≤ n) (hh : n ≤ 55490) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 7 2
  norm_num at hs
  have ht := log_lower (x := (55059:ℝ)) (b := 54675) (by norm_num) (by norm_num)
  have hq : (1996456609667449 / 182890000000000 : ℝ) ≤ Real.log (55059:ℝ) := by linarith
  exact interval 55059 55490 5596 n (1996456609667449 / 182890000000000 : ℝ) (by norm_num) hl hh
    (cp5596.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound325 (n : ℕ) (hl : 55491 ≤ n) (hh : n ≤ 55891) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 3 0
  norm_num at hs
  have ht := log_lower (x := (55491:ℝ)) (b := 55296) (by norm_num) (by norm_num)
  have hq : (504264392550419 / 46161250000000 : ℝ) ≤ Real.log (55491:ℝ) := by linarith
  exact interval 55491 55891 5632 n (504264392550419 / 46161250000000 : ℝ) (by norm_num) hl hh
    (cp5632.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound326 (n : ℕ) (hl : 55892 ≤ n) (hh : n ≤ 56329) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 3 0
  norm_num at hs
  have ht := log_lower (x := (55892:ℝ)) (b := 55296) (by norm_num) (by norm_num)
  have hq : (379817389036367 / 34746250000000 : ℝ) ≤ Real.log (55892:ℝ) := by linarith
  exact interval 55892 56329 5672 n (379817389036367 / 34746250000000 : ℝ) (by norm_num) hl hh
    (cp5672.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound327 (n : ℕ) (hl : 56330 ≤ n) (hh : n ≤ 56761) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 5
  norm_num at hs
  have ht := log_lower (x := (56330:ℝ)) (b := 56250) (by norm_num) (by norm_num)
  have hq : (153938831658813 / 14072500000000 : ℝ) ≤ Real.log (56330:ℝ) := by linarith
  exact interval 56330 56761 5711 n (153938831658813 / 14072500000000 : ℝ) (by norm_num) hl hh
    (cp5711.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound328 (n : ℕ) (hl : 56762 ≤ n) (hh : n ≤ 57232) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 5
  norm_num at hs
  have ht := log_lower (x := (56762:ℝ)) (b := 56250) (by norm_num) (by norm_num)
  have hq : (773187299850141 / 70632500000000 : ℝ) ≤ Real.log (56762:ℝ) := by linarith
  exact interval 56762 57232 5754 n (773187299850141 / 70632500000000 : ℝ) (by norm_num) hl hh
    (cp5754.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound329 (n : ℕ) (hl : 57233 ≤ n) (hh : n ≤ 57778) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 2 5
  norm_num at hs
  have ht := log_lower (x := (57233:ℝ)) (b := 56250) (by norm_num) (by norm_num)
  have hq : (3107983177853451 / 283707500000000 : ℝ) ≤ Real.log (57233:ℝ) := by linarith
  exact interval 57233 57778 5804 n (3107983177853451 / 283707500000000 : ℝ) (by norm_num) hl hh
    (cp5804.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound330 (n : ℕ) (hl : 57779 ≤ n) (hh : n ≤ 58311) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 2 2
  norm_num at hs
  have ht := log_lower (x := (57779:ℝ)) (b := 57600) (by norm_num) (by norm_num)
  have hq : (316264819090719 / 28844750000000 : ℝ) ≤ Real.log (57779:ℝ) := by linarith
  exact interval 57779 58311 5852 n (316264819090719 / 28844750000000 : ℝ) (by norm_num) hl hh
    (cp5852.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound331 (n : ℕ) (hl : 58312 ≤ n) (hh : n ≤ 58873) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 2 2
  norm_num at hs
  have ht := log_lower (x := (58312:ℝ)) (b := 57600) (by norm_num) (by norm_num)
  have hq : (39748988670429 / 3622250000000 : ℝ) ≤ Real.log (58312:ℝ) := by linarith
  exact interval 58312 58873 5903 n (39748988670429 / 3622250000000 : ℝ) (by norm_num) hl hh
    (cp5903.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound332 (n : ℕ) (hl : 58874 ≤ n) (hh : n ≤ 59389) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 6 1
  norm_num at hs
  have ht := log_lower (x := (58874:ℝ)) (b := 58320) (by norm_num) (by norm_num)
  have hq : (1287159840517213 / 117194000000000 : ℝ) ≤ Real.log (58874:ℝ) := by linarith
  exact interval 58874 59389 5949 n (1287159840517213 / 117194000000000 : ℝ) (by norm_num) hl hh
    (cp5949.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound333 (n : ℕ) (hl : 59390 ≤ n) (hh : n ≤ 59981) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 10 0
  norm_num at hs
  have ht := log_lower (x := (59390:ℝ)) (b := 59049) (by norm_num) (by norm_num)
  have hq : (260373481675303 / 23687800000000 : ℝ) ≤ Real.log (59390:ℝ) := by linarith
  exact interval 59390 59981 6003 n (260373481675303 / 23687800000000 : ℝ) (by norm_num) hl hh
    (cp6003.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound334 (n : ℕ) (hl : 59982 ≤ n) (hh : n ≤ 60570) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 10 0
  norm_num at hs
  have ht := log_lower (x := (59982:ℝ)) (b := 59049) (by norm_num) (by norm_num)
  have hq : (87303679541629 / 7935400000000 : ℝ) ≤ Real.log (59982:ℝ) := by linarith
  exact interval 59982 60570 6056 n (87303679541629 / 7935400000000 : ℝ) (by norm_num) hl hh
    (cp6056.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound335 (n : ℕ) (hl : 60571 ≤ n) (hh : n ≤ 61110) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 1 4
  norm_num at hs
  have ht := log_lower (x := (60571:ℝ)) (b := 60000) (by norm_num) (by norm_num)
  have hq : (1659595224640229 / 150713750000000 : ℝ) ≤ Real.log (60571:ℝ) := by linarith
  exact interval 60571 61110 6104 n (1659595224640229 / 150713750000000 : ℝ) (by norm_num) hl hh
    (cp6104.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound336 (n : ℕ) (hl : 61111 ≤ n) (hh : n ≤ 61665) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 5 3
  norm_num at hs
  have ht := log_lower (x := (61111:ℝ)) (b := 60750) (by norm_num) (by norm_num)
  have hq : (13429627092754017 / 1218610000000000 : ℝ) ≤ Real.log (61111:ℝ) := by linarith
  exact interval 61111 61665 6154 n (13429627092754017 / 1218610000000000 : ℝ) (by norm_num) hl hh
    (cp6154.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound337 (n : ℕ) (hl : 61666 ≤ n) (hh : n ≤ 62222) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 12 1 1
  norm_num at hs
  have ht := log_lower (x := (61666:ℝ)) (b := 61440) (by norm_num) (by norm_num)
  have hq : (1697245186694783 / 153882500000000 : ℝ) ≤ Real.log (61666:ℝ) := by linarith
  exact interval 61666 62222 6204 n (1697245186694783 / 153882500000000 : ℝ) (by norm_num) hl hh
    (cp6204.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound338 (n : ℕ) (hl : 62223 ≤ n) (hh : n ≤ 62790) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 5 0
  norm_num at hs
  have ht := log_lower (x := (62223:ℝ)) (b := 62208) (by norm_num) (by norm_num)
  have hq : (4578430342289973 / 414770000000000 : ℝ) ≤ Real.log (62223:ℝ) := by linarith
  exact interval 62223 62790 6255 n (4578430342289973 / 414770000000000 : ℝ) (by norm_num) hl hh
    (cp6255.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound339 (n : ℕ) (hl : 62791 ≤ n) (hh : n ≤ 63309) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 6
  norm_num at hs
  have ht := log_lower (x := (62791:ℝ)) (b := 62500) (by norm_num) (by norm_num)
  have hq : (1730200899442263 / 156613750000000 : ℝ) ≤ Real.log (62791:ℝ) := by linarith
  exact interval 62791 63309 6301 n (1730200899442263 / 156613750000000 : ℝ) (by norm_num) hl hh
    (cp6301.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound340 (n : ℕ) (hl : 63310 ≤ n) (hh : n ≤ 63763) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 6
  norm_num at hs
  have ht := log_lower (x := (63310:ℝ)) (b := 62500) (by norm_num) (by norm_num)
  have hq : (173866249498233 / 15726250000000 : ℝ) ≤ Real.log (63310:ℝ) := by linarith
  exact interval 63310 63763 6341 n (173866249498233 / 15726250000000 : ℝ) (by norm_num) hl hh
    (cp6341.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound341 (n : ℕ) (hl : 63764 ≤ n) (hh : n ≤ 64342) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 0 6
  norm_num at hs
  have ht := log_lower (x := (63764:ℝ)) (b := 62500) (by norm_num) (by norm_num)
  have hq : (218258044140419 / 19728750000000 : ℝ) ≤ Real.log (63764:ℝ) := by linarith
  exact interval 63764 64342 6394 n (218258044140419 / 19728750000000 : ℝ) (by norm_num) hl hh
    (cp6394.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound342 (n : ℕ) (hl : 64343 ≤ n) (hh : n ≤ 64883) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 0 3
  norm_num at hs
  have ht := log_lower (x := (64343:ℝ)) (b := 64000) (by norm_num) (by norm_num)
  have hq : (3552528917465357 / 320857500000000 : ℝ) ≤ Real.log (64343:ℝ) := by linarith
  exact interval 64343 64883 6442 n (3552528917465357 / 320857500000000 : ℝ) (by norm_num) hl hh
    (cp6442.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound343 (n : ℕ) (hl : 64884 ≤ n) (hh : n ≤ 65361) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 4 2
  norm_num at hs
  have ht := log_lower (x := (64884:ℝ)) (b := 64800) (by norm_num) (by norm_num)
  have hq : (1197454109312407 / 108070000000000 : ℝ) ≤ Real.log (64884:ℝ) := by linarith
  exact interval 64884 65361 6484 n (1197454109312407 / 108070000000000 : ℝ) (by norm_num) hl hh
    (cp6484.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound344 (n : ℕ) (hl : 65362 ≤ n) (hh : n ≤ 65852) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 4 2
  norm_num at hs
  have ht := log_lower (x := (65362:ℝ)) (b := 64800) (by norm_num) (by norm_num)
  have hq : (7215983611377881 / 650810000000000 : ℝ) ≤ Real.log (65362:ℝ) := by linarith
  exact interval 65362 65852 6528 n (7215983611377881 / 650810000000000 : ℝ) (by norm_num) hl hh
    (cp6528.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound345 (n : ℕ) (hl : 65853 ≤ n) (hh : n ≤ 66416) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 1
  norm_num at hs
  have ht := log_lower (x := (65853:ℝ)) (b := 65610) (by norm_num) (by norm_num)
  have hq : (30012462598623 / 2705000000000 : ℝ) ≤ Real.log (65853:ℝ) := by linarith
  exact interval 65853 66416 6579 n (30012462598623 / 2705000000000 : ℝ) (by norm_num) hl hh
    (cp6579.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound346 (n : ℕ) (hl : 66417 ≤ n) (hh : n ≤ 66916) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 1
  norm_num at hs
  have ht := log_lower (x := (66417:ℝ)) (b := 65610) (by norm_num) (by norm_num)
  have hq : (2443315464885027 / 220045000000000 : ℝ) ≤ Real.log (66417:ℝ) := by linarith
  exact interval 66417 66916 6623 n (2443315464885027 / 220045000000000 : ℝ) (by norm_num) hl hh
    (cp6623.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound347 (n : ℕ) (hl : 66917 ≤ n) (hh : n ≤ 67401) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 1
  norm_num at hs
  have ht := log_lower (x := (66917:ℝ)) (b := 65610) (by norm_num) (by norm_num)
  have hq : (7362675103156581 / 662635000000000 : ℝ) ≤ Real.log (66917:ℝ) := by linarith
  exact interval 66917 67401 6666 n (7362675103156581 / 662635000000000 : ℝ) (by norm_num) hl hh
    (cp6666.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound348 (n : ℕ) (hl : 67402 ≤ n) (hh : n ≤ 67914) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 8 1
  norm_num at hs
  have ht := log_lower (x := (67402:ℝ)) (b := 65610) (by norm_num) (by norm_num)
  have hq : (1848605487600759 / 166265000000000 : ℝ) ≤ Real.log (67402:ℝ) := by linarith
  exact interval 67402 67914 6712 n (1848605487600759 / 166265000000000 : ℝ) (by norm_num) hl hh
    (cp6712.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound349 (n : ℕ) (hl : 67915 ≤ n) (hh : n ≤ 68482) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 4
  norm_num at hs
  have ht := log_lower (x := (67915:ℝ)) (b := 67500) (by norm_num) (by norm_num)
  have hq : (3013257879117499 / 270830000000000 : ℝ) ≤ Real.log (67915:ℝ) := by linarith
  exact interval 67915 68482 6763 n (3013257879117499 / 270830000000000 : ℝ) (by norm_num) hl hh
    (cp6763.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound350 (n : ℕ) (hl : 68483 ≤ n) (hh : n ≤ 69004) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 4
  norm_num at hs
  have ht := log_lower (x := (68483:ℝ)) (b := 67500) (by norm_num) (by norm_num)
  have hq : (15140810330319199 / 1359830000000000 : ℝ) ≤ Real.log (68483:ℝ) := by linarith
  exact interval 68483 69004 6809 n (15140810330319199 / 1359830000000000 : ℝ) (by norm_num) hl hh
    (cp6809.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound351 (n : ℕ) (hl : 69005 ≤ n) (hh : n ≤ 69522) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 3 4
  norm_num at hs
  have ht := log_lower (x := (69005:ℝ)) (b := 67500) (by norm_num) (by norm_num)
  have hq : (3041859223785653 / 273010000000000 : ℝ) ≤ Real.log (69005:ℝ) := by linarith
  exact interval 69005 69522 6855 n (3041859223785653 / 273010000000000 : ℝ) (by norm_num) hl hh
    (cp6855.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound352 (n : ℕ) (hl : 69523 ≤ n) (hh : n ≤ 70051) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 9 3 1
  norm_num at hs
  have ht := log_lower (x := (69523:ℝ)) (b := 69120) (by norm_num) (by norm_num)
  have hq : (3091576103367043 / 277286000000000 : ℝ) ≤ Real.log (69523:ℝ) := by linarith
  exact interval 69523 70051 6902 n (3091576103367043 / 277286000000000 : ℝ) (by norm_num) hl hh
    (cp6902.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound353 (n : ℕ) (hl : 70052 ≤ n) (hh : n ≤ 70499) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 7 0
  norm_num at hs
  have ht := log_lower (x := (70052:ℝ)) (b := 69984) (by norm_num) (by norm_num)
  have hq : (390595171432289 / 35009000000000 : ℝ) ≤ Real.log (70052:ℝ) := by linarith
  exact interval 70052 70499 6941 n (390595171432289 / 35009000000000 : ℝ) (by norm_num) hl hh
    (cp6941.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound354 (n : ℕ) (hl : 70500 ≤ n) (hh : n ≤ 70991) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 7 0
  norm_num at hs
  have ht := log_lower (x := (70500:ℝ)) (b := 69984) (by norm_num) (by norm_num)
  have hq : (130689548629147 / 11707000000000 : ℝ) ≤ Real.log (70500:ℝ) := by linarith
  exact interval 70500 70991 6985 n (130689548629147 / 11707000000000 : ℝ) (by norm_num) hl hh
    (cp6985.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound355 (n : ℕ) (hl : 70992 ≤ n) (hh : n ≤ 71507) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 7 0
  norm_num at hs
  have ht := log_lower (x := (70992:ℝ)) (b := 69984) (by norm_num) (by norm_num)
  have hq : (10935745460659 / 979000000000 : ℝ) ≤ Real.log (70992:ℝ) := by linarith
  exact interval 70992 71507 7031 n (10935745460659 / 979000000000 : ℝ) (by norm_num) hl hh
    (cp7031.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound356 (n : ℕ) (hl : 71508 ≤ n) (hh : n ≤ 72087) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 5 7 0
  norm_num at hs
  have ht := log_lower (x := (71508:ℝ)) (b := 69984) (by norm_num) (by norm_num)
  have hq : (131794654470511 / 11791000000000 : ℝ) ≤ Real.log (71508:ℝ) := by linarith
  exact interval 71508 72087 7083 n (131794654470511 / 11791000000000 : ℝ) (by norm_num) hl hh
    (cp7083.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound357 (n : ℕ) (hl : 72088 ≤ n) (hh : n ≤ 72674) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 2 3
  norm_num at hs
  have ht := log_lower (x := (72088:ℝ)) (b := 72000) (by norm_num) (by norm_num)
  have hq : (2014646137579527 / 180110000000000 : ℝ) ≤ Real.log (72088:ℝ) := by linarith
  exact interval 72088 72674 7135 n (2014646137579527 / 180110000000000 : ℝ) (by norm_num) hl hh
    (cp7135.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound358 (n : ℕ) (hl : 72675 ≤ n) (hh : n ≤ 73262) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 2 3
  norm_num at hs
  have ht := log_lower (x := (72675:ℝ)) (b := 72000) (by norm_num) (by norm_num)
  have hq : (71975829574351 / 6430000000000 : ℝ) ≤ Real.log (72675:ℝ) := by linarith
  exact interval 72675 73262 7187 n (71975829574351 / 6430000000000 : ℝ) (by norm_num) hl hh
    (cp7187.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound359 (n : ℕ) (hl : 73263 ≤ n) (hh : n ≤ 73830) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 6 2
  norm_num at hs
  have ht := log_lower (x := (73263:ℝ)) (b := 72900) (by norm_num) (by norm_num)
  have hq : (2728817162205901 / 243605000000000 : ℝ) ≤ Real.log (73263:ℝ) := by linarith
  exact interval 73263 73830 7237 n (2728817162205901 / 243605000000000 : ℝ) (by norm_num) hl hh
    (cp7237.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound360 (n : ℕ) (hl : 73831 ≤ n) (hh : n ≤ 74396) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 2 0
  norm_num at hs
  have ht := log_lower (x := (73831:ℝ)) (b := 73728) (by norm_num) (by norm_num)
  have hq : (16540676234700831 / 1475590000000000 : ℝ) ≤ Real.log (73831:ℝ) := by linarith
  exact interval 73831 74396 7287 n (16540676234700831 / 1475590000000000 : ℝ) (by norm_num) hl hh
    (cp7287.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound361 (n : ℕ) (hl : 74397 ≤ n) (hh : n ≤ 74983) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 2 0
  norm_num at hs
  have ht := log_lower (x := (74397:ℝ)) (b := 73728) (by norm_num) (by norm_num)
  have hq : (8861564957511 / 790000000000 : ℝ) ≤ Real.log (74397:ℝ) := by linarith
  exact interval 74397 74983 7339 n (8861564957511 / 790000000000 : ℝ) (by norm_num) hl hh
    (cp7339.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound362 (n : ℕ) (hl : 74984 ≤ n) (hh : n ≤ 75593) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 13 2 0
  norm_num at hs
  have ht := log_lower (x := (74984:ℝ)) (b := 73728) (by norm_num) (by norm_num)
  have hq : (2086620758116101 / 185890000000000 : ℝ) ≤ Real.log (74984:ℝ) := by linarith
  exact interval 74984 75593 7393 n (2086620758116101 / 185890000000000 : ℝ) (by norm_num) hl hh
    (cp7393.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound363 (n : ℕ) (hl : 75594 ≤ n) (hh : n ≤ 76206) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 1 5
  norm_num at hs
  have ht := log_lower (x := (75594:ℝ)) (b := 75000) (by norm_num) (by norm_num)
  have hq : (2819403838681991 / 250990000000000 : ℝ) ≤ Real.log (75594:ℝ) := by linarith
  exact interval 75594 76206 7447 n (2819403838681991 / 250990000000000 : ℝ) (by norm_num) hl hh
    (cp7447.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound364 (n : ℕ) (hl : 76207 ≤ n) (hh : n ≤ 76809) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 1 5
  norm_num at hs
  have ht := log_lower (x := (76207:ℝ)) (b := 75000) (by norm_num) (by norm_num)
  have hq : (16997493774078163 / 1512070000000000 : ℝ) ≤ Real.log (76207:ℝ) := by linarith
  exact interval 76207 76809 7500 n (16997493774078163 / 1512070000000000 : ℝ) (by norm_num) hl hh
    (cp7500.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound365 (n : ℕ) (hl : 76810 ≤ n) (hh : n ≤ 77390) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 1 2
  norm_num at hs
  have ht := log_lower (x := (76810:ℝ)) (b := 76800) (by norm_num) (by norm_num)
  have hq : (1727972732712121 / 153610000000000 : ℝ) ≤ Real.log (76810:ℝ) := by linarith
  exact interval 76810 77390 7551 n (1727972732712121 / 153610000000000 : ℝ) (by norm_num) hl hh
    (cp7551.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound366 (n : ℕ) (hl : 77391 ≤ n) (hh : n ≤ 77991) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 1 2
  norm_num at hs
  have ht := log_lower (x := (77391:ℝ)) (b := 76800) (by norm_num) (by norm_num)
  have hq : (5785567928077917 / 513970000000000 : ℝ) ≤ Real.log (77391:ℝ) := by linarith
  exact interval 77391 77991 7604 n (5785567928077917 / 513970000000000 : ℝ) (by norm_num) hl hh
    (cp7604.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound367 (n : ℕ) (hl : 77992 ≤ n) (hh : n ≤ 78635) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 6 5 1
  norm_num at hs
  have ht := log_lower (x := (77992:ℝ)) (b := 77760) (by norm_num) (by norm_num)
  have hq : (1096529273290827 / 97345000000000 : ℝ) ≤ Real.log (77992:ℝ) := by linarith
  exact interval 77992 78635 7661 n (1096529273290827 / 97345000000000 : ℝ) (by norm_num) hl hh
    (cp7661.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound368 (n : ℕ) (hl : 78636 ≤ n) (hh : n ≤ 79252) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 0 7
  norm_num at hs
  have ht := log_lower (x := (78636:ℝ)) (b := 78125) (by norm_num) (by norm_num)
  have hq : (17671016759904221 / 1567610000000000 : ℝ) ≤ Real.log (78636:ℝ) := by linarith
  exact interval 78636 79252 7715 n (17671016759904221 / 1567610000000000 : ℝ) (by norm_num) hl hh
    (cp7715.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound369 (n : ℕ) (hl : 79253 ≤ n) (hh : n ≤ 79837) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 9 0
  norm_num at hs
  have ht := log_lower (x := (79253:ℝ)) (b := 78732) (by norm_num) (by norm_num)
  have hq : (3564268152294887 / 315970000000000 : ℝ) ≤ Real.log (79253:ℝ) := by linarith
  exact interval 79253 79837 7766 n (3564268152294887 / 315970000000000 : ℝ) (by norm_num) hl hh
    (cp7766.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound370 (n : ℕ) (hl : 79838 ≤ n) (hh : n ≤ 80439) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 2 9 0
  norm_num at hs
  have ht := log_lower (x := (79838:ℝ)) (b := 78732) (by norm_num) (by norm_num)
  have hq : (1789899252047347 / 158570000000000 : ℝ) ≤ Real.log (79838:ℝ) := by linarith
  exact interval 79838 80439 7819 n (1789899252047347 / 158570000000000 : ℝ) (by norm_num) hl hh
    (cp7819.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound371 (n : ℕ) (hl : 80440 ≤ n) (hh : n ≤ 81054) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 0 4
  norm_num at hs
  have ht := log_lower (x := (80440:ℝ)) (b := 80000) (by norm_num) (by norm_num)
  have hq : (453053152462243 / 40110000000000 : ℝ) ≤ Real.log (80440:ℝ) := by linarith
  exact interval 80440 81054 7873 n (453053152462243 / 40110000000000 : ℝ) (by norm_num) hl hh
    (cp7873.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound372 (n : ℕ) (hl : 81055 ≤ n) (hh : n ≤ 81753) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 4 3
  norm_num at hs
  have ht := log_lower (x := (81055:ℝ)) (b := 81000) (by norm_num) (by norm_num)
  have hq : (1831688739195349 / 162055000000000 : ℝ) ≤ Real.log (81055:ℝ) := by linarith
  exact interval 81055 81753 7935 n (1831688739195349 / 162055000000000 : ℝ) (by norm_num) hl hh
    (cp7935.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound373 (n : ℕ) (hl : 81754 ≤ n) (hh : n ≤ 82450) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 4 3
  norm_num at hs
  have ht := log_lower (x := (81754:ℝ)) (b := 81000) (by norm_num) (by norm_num)
  have hq : (4602467450232943 / 406885000000000 : ℝ) ≤ Real.log (81754:ℝ) := by linarith
  exact interval 81754 82450 7996 n (4602467450232943 / 406885000000000 : ℝ) (by norm_num) hl hh
    (cp7996.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound374 (n : ℕ) (hl : 82451 ≤ n) (hh : n ≤ 83147) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 14 0 1
  norm_num at hs
  have ht := log_lower (x := (82451:ℝ)) (b := 81920) (by norm_num) (by norm_num)
  have hq : (3721346103011883 / 328742000000000 : ℝ) ≤ Real.log (82451:ℝ) := by linarith
  exact interval 82451 83147 8057 n (3721346103011883 / 328742000000000 : ℝ) (by norm_num) hl hh
    (cp8057.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound375 (n : ℕ) (hl : 83148 ≤ n) (hh : n ≤ 83856) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 4 0
  norm_num at hs
  have ht := log_lower (x := (83148:ℝ)) (b := 82944) (by norm_num) (by norm_num)
  have hq : (156796071965837 / 13841000000000 : ℝ) ≤ Real.log (83148:ℝ) := by linarith
  exact interval 83148 83856 8119 n (156796071965837 / 13841000000000 : ℝ) (by norm_num) hl hh
    (cp8119.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound376 (n : ℕ) (hl : 83857 ≤ n) (hh : n ≤ 84545) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 10 4 0
  norm_num at hs
  have ht := log_lower (x := (83857:ℝ)) (b := 82944) (by norm_num) (by norm_num)
  have hq : (1891000941548557 / 166801000000000 : ℝ) ≤ Real.log (83857:ℝ) := by linarith
  exact interval 83857 84545 8179 n (1891000941548557 / 166801000000000 : ℝ) (by norm_num) hl hh
    (cp8179.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound377 (n : ℕ) (hl : 84546 ≤ n) (hh : n ≤ 85263) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 5
  norm_num at hs
  have ht := log_lower (x := (84546:ℝ)) (b := 84375) (by norm_num) (by norm_num)
  have hq : (212935263008363 / 18769000000000 : ℝ) ≤ Real.log (84546:ℝ) := by linarith
  exact interval 84546 85263 8242 n (212935263008363 / 18769000000000 : ℝ) (by norm_num) hl hh
    (cp8242.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound378 (n : ℕ) (hl : 85264 ≤ n) (hh : n ≤ 85965) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 5
  norm_num at hs
  have ht := log_lower (x := (85264:ℝ)) (b := 84375) (by norm_num) (by norm_num)
  have hq : (1925997660049853 / 169639000000000 : ℝ) ≤ Real.log (85264:ℝ) := by linarith
  exact interval 85264 85965 8303 n (1925997660049853 / 169639000000000 : ℝ) (by norm_num) hl hh
    (cp8303.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound379 (n : ℕ) (hl : 85966 ≤ n) (hh : n ≤ 86623) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 3 5
  norm_num at hs
  have ht := log_lower (x := (85966:ℝ)) (b := 84375) (by norm_num) (by norm_num)
  have hq : (1935364464601607 / 170341000000000 : ℝ) ≤ Real.log (85966:ℝ) := by linarith
  exact interval 85966 86623 8360 n (1935364464601607 / 170341000000000 : ℝ) (by norm_num) hl hh
    (cp8360.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound380 (n : ℕ) (hl : 86624 ≤ n) (hh : n ≤ 87320) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 3 2
  norm_num at hs
  have ht := log_lower (x := (86624:ℝ)) (b := 86400) (by norm_num) (by norm_num)
  have hq : (307369895712727 / 27035000000000 : ℝ) ≤ Real.log (86624:ℝ) := by linarith
  exact interval 86624 87320 8421 n (307369895712727 / 27035000000000 : ℝ) (by norm_num) hl hh
    (cp8421.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound381 (n : ℕ) (hl : 87321 ≤ n) (hh : n ≤ 87989) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 3 2
  norm_num at hs
  have ht := log_lower (x := (87321:ℝ)) (b := 86400) (by norm_num) (by norm_num)
  have hq : (3294139920665227 / 289535000000000 : ℝ) ≤ Real.log (87321:ℝ) := by linarith
  exact interval 87321 87989 8479 n (3294139920665227 / 289535000000000 : ℝ) (by norm_num) hl hh
    (cp8479.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound382 (n : ℕ) (hl : 87990 ≤ n) (hh : n ≤ 88708) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 1
  norm_num at hs
  have ht := log_lower (x := (87990:ℝ)) (b := 87480) (by norm_num) (by norm_num)
  have hq : (665907388498223 / 58490000000000 : ℝ) ≤ Real.log (87990:ℝ) := by linarith
  exact interval 87990 88708 8542 n (665907388498223 / 58490000000000 : ℝ) (by norm_num) hl hh
    (cp8542.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound383 (n : ℕ) (hl : 88709 ≤ n) (hh : n ≤ 89287) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 1
  norm_num at hs
  have ht := log_lower (x := (88709:ℝ)) (b := 87480) (by norm_num) (by norm_num)
  have hq : (20073417854695403 / 1761890000000000 : ℝ) ≤ Real.log (88709:ℝ) := by linarith
  exact interval 88709 89287 8591 n (20073417854695403 / 1761890000000000 : ℝ) (by norm_num) hl hh
    (cp8591.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound384 (n : ℕ) (hl : 89288 ≤ n) (hh : n ≤ 89925) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 1
  norm_num at hs
  have ht := log_lower (x := (89288:ℝ)) (b := 87480) (by norm_num) (by norm_num)
  have hq : (157428775177987 / 13810000000000 : ℝ) ≤ Real.log (89288:ℝ) := by linarith
  exact interval 89288 89925 8647 n (157428775177987 / 13810000000000 : ℝ) (by norm_num) hl hh
    (cp8647.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound385 (n : ℕ) (hl : 89926 ≤ n) (hh : n ≤ 90611) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 3 7 1
  norm_num at hs
  have ht := log_lower (x := (89926:ℝ)) (b := 87480) (by norm_num) (by norm_num)
  have hq : (10118121149249081 / 887030000000000 : ℝ) ≤ Real.log (89926:ℝ) := by linarith
  exact interval 89926 90611 8707 n (10118121149249081 / 887030000000000 : ℝ) (by norm_num) hl hh
    (cp8707.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound386 (n : ℕ) (hl : 90612 ≤ n) (hh : n ≤ 91323) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 2 4
  norm_num at hs
  have ht := log_lower (x := (90612:ℝ)) (b := 90000) (by norm_num) (by norm_num)
  have hq : (286328766705529 / 25085000000000 : ℝ) ≤ Real.log (90612:ℝ) := by linarith
  exact interval 90612 91323 8769 n (286328766705529 / 25085000000000 : ℝ) (by norm_num) hl hh
    (cp8769.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound387 (n : ℕ) (hl : 91324 ≤ n) (hh : n ≤ 92038) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 6 3
  norm_num at hs
  have ht := log_lower (x := (91324:ℝ)) (b := 91125) (by norm_num) (by norm_num)
  have hq : (20839632935308871 / 1824490000000000 : ℝ) ≤ Real.log (91324:ℝ) := by linarith
  exact interval 91324 92038 8831 n (20839632935308871 / 1824490000000000 : ℝ) (by norm_num) hl hh
    (cp8831.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound388 (n : ℕ) (hl : 92039 ≤ n) (hh : n ≤ 92722) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 6 3
  norm_num at hs
  have ht := log_lower (x := (92039:ℝ)) (b := 91125) (by norm_num) (by norm_num)
  have hq : (5233896461426089 / 457910000000000 : ℝ) ≤ Real.log (92039:ℝ) := by linarith
  exact interval 92039 92722 8890 n (5233896461426089 / 457910000000000 : ℝ) (by norm_num) hl hh
    (cp8890.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound389 (n : ℕ) (hl : 92723 ≤ n) (hh : n ≤ 93497) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 11 2 1
  norm_num at hs
  have ht := log_lower (x := (92723:ℝ)) (b := 92160) (by norm_num) (by norm_num)
  have hq : (10572878062493529 / 924415000000000 : ℝ) ≤ Real.log (92723:ℝ) := by linarith
  exact interval 92723 93497 8958 n (10572878062493529 / 924415000000000 : ℝ) (by norm_num) hl hh
    (cp8958.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound390 (n : ℕ) (hl : 93498 ≤ n) (hh : n ≤ 94324) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 7 6 0
  norm_num at hs
  have ht := log_lower (x := (93498:ℝ)) (b := 93312) (by norm_num) (by norm_num)
  have hq : (712723447650337 / 62270000000000 : ℝ) ≤ Real.log (93498:ℝ) := by linarith
  exact interval 93498 94324 9030 n (712723447650337 / 62270000000000 : ℝ) (by norm_num) hl hh
    (cp9030.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound391 (n : ℕ) (hl : 94325 ≤ n) (hh : n ≤ 95094) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 6
  norm_num at hs
  have ht := log_lower (x := (94325:ℝ)) (b := 93750) (by norm_num) (by norm_num)
  have hq : (430861074845899 / 37615000000000 : ℝ) ≤ Real.log (94325:ℝ) := by linarith
  exact interval 94325 95094 9096 n (430861074845899 / 37615000000000 : ℝ) (by norm_num) hl hh
    (cp9096.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound392 (n : ℕ) (hl : 95095 ≤ n) (hh : n ≤ 95910) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 6
  norm_num at hs
  have ht := log_lower (x := (95095:ℝ)) (b := 93750) (by norm_num) (by norm_num)
  have hq : (2164660632175297 / 188845000000000 : ℝ) ≤ Real.log (95095:ℝ) := by linarith
  exact interval 95095 95910 9167 n (2164660632175297 / 188845000000000 : ℝ) (by norm_num) hl hh
    (cp9167.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound393 (n : ℕ) (hl : 95911 ≤ n) (hh : n ≤ 96785) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 1 1 6
  norm_num at hs
  have ht := log_lower (x := (95911:ℝ)) (b := 93750) (by norm_num) (by norm_num)
  have hq : (10878172579602293 / 948305000000000 : ℝ) ≤ Real.log (95911:ℝ) := by linarith
  exact interval 95911 96785 9243 n (10878172579602293 / 948305000000000 : ℝ) (by norm_num) hl hh
    (cp9243.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound394 (n : ℕ) (hl : 96786 ≤ n) (hh : n ≤ 97644) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 8 1 3
  norm_num at hs
  have ht := log_lower (x := (96786:ℝ)) (b := 96000) (by norm_num) (by norm_num)
  have hq : (1844360782619409 / 160655000000000 : ℝ) ≤ Real.log (96786:ℝ) := by linarith
  exact interval 96786 97644 9317 n (1844360782619409 / 160655000000000 : ℝ) (by norm_num) hl hh
    (cp9317.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound395 (n : ℕ) (hl : 97645 ≤ n) (hh : n ≤ 98482) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 4 5 2
  norm_num at hs
  have ht := log_lower (x := (97645:ℝ)) (b := 97200) (by norm_num) (by norm_num)
  have hq : (4477184932380627 / 389690000000000 : ℝ) ≤ Real.log (97645:ℝ) := by linarith
  exact interval 97645 98482 9389 n (4477184932380627 / 389690000000000 : ℝ) (by norm_num) hl hh
    (cp9389.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound396 (n : ℕ) (hl : 98483 ≤ n) (hh : n ≤ 99286) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 9 1
  norm_num at hs
  have ht := log_lower (x := (98483:ℝ)) (b := 98415) (by norm_num) (by norm_num)
  have hq : (353728463669641 / 30765312500000 : ℝ) ≤ Real.log (98483:ℝ) := by linarith
  exact interval 98483 99286 9458 n (353728463669641 / 30765312500000 : ℝ) (by norm_num) hl hh
    (cp9458.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

lemma bound397 (n : ℕ) (hl : 99287 ≤ n) (hh : n ≤ 100000) :
    (n:ℝ) / (Real.log n - 1) ≤ n.primeCounting := by
  have hs := log_smooth 0 9 1
  norm_num at hs
  have ht := log_lower (x := (99287:ℝ)) (b := 98415) (by norm_num) (by norm_num)
  have hq : (355424017826059 / 30890937500000 : ℝ) ≤ Real.log (99287:ℝ) := by linarith
  exact interval 99287 100000 9531 n (355424017826059 / 30890937500000 : ℝ) (by norm_num) hl hh
    (cp9531.trans (Nat.monotone_primeCounting (by norm_num))) hq (by norm_num) (by norm_num)

end OMA.PrimeCount

open OMA.PrimeCount

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a062854_R1_H2_R1.H1 := by
  intro n hh hl
  by_cases h1 : n ≤ 20198
  ·
    by_cases h2 : n ≤ 9541
    ·
      by_cases h3 : n ≤ 7243
      ·
        by_cases h4 : n ≤ 6064
        ·
          by_cases h5 : n ≤ 5633
          ·
            by_cases h6 : n ≤ 5465
            ·
              by_cases h7 : n ≤ 5415
              ·
                by_cases h8 : n ≤ 5398
                ·
                  exact bound0 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5406
                  ·
                    exact bound1 n (by omega) (by omega)
                  ·
                    exact bound2 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 5424
                ·
                  exact bound3 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5440
                  ·
                    exact bound4 n (by omega) (by omega)
                  ·
                    exact bound5 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 5544
              ·
                by_cases h8 : n ≤ 5484
                ·
                  exact bound6 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5517
                  ·
                    exact bound7 n (by omega) (by omega)
                  ·
                    exact bound8 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 5578
                ·
                  exact bound9 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5613
                  ·
                    exact bound10 n (by omega) (by omega)
                  ·
                    exact bound11 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 5816
            ·
              by_cases h7 : n ≤ 5700
              ·
                by_cases h8 : n ≤ 5643
                ·
                  exact bound12 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5660
                  ·
                    exact bound13 n (by omega) (by omega)
                  ·
                    exact bound14 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 5743
                ·
                  exact bound15 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5787
                  ·
                    exact bound16 n (by omega) (by omega)
                  ·
                    exact bound17 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 5962
              ·
                by_cases h8 : n ≤ 5851
                ·
                  exact bound18 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 5901
                  ·
                    exact bound19 n (by omega) (by omega)
                  ·
                    exact bound20 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 6008
                ·
                  exact bound21 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6037
                  ·
                    exact bound22 n (by omega) (by omega)
                  ·
                    exact bound23 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 6596
          ·
            by_cases h6 : n ≤ 6285
            ·
              by_cases h7 : n ≤ 6177
              ·
                by_cases h8 : n ≤ 6091
                ·
                  exact bound24 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6133
                  ·
                    exact bound25 n (by omega) (by omega)
                  ·
                    exact bound26 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 6213
                ·
                  exact bound27 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6249
                  ·
                    exact bound28 n (by omega) (by omega)
                  ·
                    exact bound29 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 6466
              ·
                by_cases h8 : n ≤ 6328
                ·
                  exact bound30 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6388
                  ·
                    exact bound31 n (by omega) (by omega)
                  ·
                    exact bound32 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 6515
                ·
                  exact bound33 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6552
                  ·
                    exact bound34 n (by omega) (by omega)
                  ·
                    exact bound35 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 6855
            ·
              by_cases h7 : n ≤ 6713
              ·
                by_cases h8 : n ≤ 6640
                ·
                  exact bound36 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6677
                  ·
                    exact bound37 n (by omega) (by omega)
                  ·
                    exact bound38 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 6765
                ·
                  exact bound39 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6810
                  ·
                    exact bound40 n (by omega) (by omega)
                  ·
                    exact bound41 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 6999
              ·
                by_cases h8 : n ≤ 6900
                ·
                  exact bound42 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 6953
                  ·
                    exact bound43 n (by omega) (by omega)
                  ·
                    exact bound44 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 7140
                ·
                  by_cases h9 : n ≤ 7068
                  ·
                    exact bound45 n (by omega) (by omega)
                  ·
                    exact bound46 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7196
                  ·
                    exact bound47 n (by omega) (by omega)
                  ·
                    exact bound48 n (by omega) (by omega)
      ·
        by_cases h4 : n ≤ 8263
        ·
          by_cases h5 : n ≤ 7596
          ·
            by_cases h6 : n ≤ 7456
            ·
              by_cases h7 : n ≤ 7388
              ·
                by_cases h8 : n ≤ 7304
                ·
                  exact bound49 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7343
                  ·
                    exact bound50 n (by omega) (by omega)
                  ·
                    exact bound51 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 7417
                ·
                  exact bound52 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7444
                  ·
                    exact bound53 n (by omega) (by omega)
                  ·
                    exact bound54 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 7500
              ·
                by_cases h8 : n ≤ 7473
                ·
                  exact bound55 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7483
                  ·
                    exact bound56 n (by omega) (by omega)
                  ·
                    exact bound57 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 7526
                ·
                  exact bound58 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7553
                  ·
                    exact bound59 n (by omega) (by omega)
                  ·
                    exact bound60 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 7949
            ·
              by_cases h7 : n ≤ 7775
              ·
                by_cases h8 : n ≤ 7657
                ·
                  exact bound61 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7713
                  ·
                    exact bound62 n (by omega) (by omega)
                  ·
                    exact bound63 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 7839
                ·
                  exact bound64 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 7887
                  ·
                    exact bound65 n (by omega) (by omega)
                  ·
                    exact bound66 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 8098
              ·
                by_cases h8 : n ≤ 8012
                ·
                  exact bound67 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8060
                  ·
                    exact bound68 n (by omega) (by omega)
                  ·
                    exact bound69 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 8181
                ·
                  by_cases h9 : n ≤ 8143
                  ·
                    exact bound70 n (by omega) (by omega)
                  ·
                    exact bound71 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8225
                  ·
                    exact bound72 n (by omega) (by omega)
                  ·
                    exact bound73 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 8714
          ·
            by_cases h6 : n ≤ 8530
            ·
              by_cases h7 : n ≤ 8409
              ·
                by_cases h8 : n ≤ 8308
                ·
                  exact bound74 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8362
                  ·
                    exact bound75 n (by omega) (by omega)
                  ·
                    exact bound76 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 8447
                ·
                  exact bound77 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8500
                  ·
                    exact bound78 n (by omega) (by omega)
                  ·
                    exact bound79 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 8613
              ·
                by_cases h8 : n ≤ 8558
                ·
                  exact bound80 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8586
                  ·
                    exact bound81 n (by omega) (by omega)
                  ·
                    exact bound82 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 8641
                ·
                  exact bound83 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8677
                  ·
                    exact bound84 n (by omega) (by omega)
                  ·
                    exact bound85 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 9088
            ·
              by_cases h7 : n ≤ 8894
              ·
                by_cases h8 : n ≤ 8767
                ·
                  exact bound86 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 8830
                  ·
                    exact bound87 n (by omega) (by omega)
                  ·
                    exact bound88 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 8967
                ·
                  exact bound89 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 9024
                  ·
                    exact bound90 n (by omega) (by omega)
                  ·
                    exact bound91 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 9264
              ·
                by_cases h8 : n ≤ 9145
                ·
                  exact bound92 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 9201
                  ·
                    exact bound93 n (by omega) (by omega)
                  ·
                    exact bound94 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 9394
                ·
                  by_cases h9 : n ≤ 9329
                  ·
                    exact bound95 n (by omega) (by omega)
                  ·
                    exact bound96 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 9459
                  ·
                    exact bound97 n (by omega) (by omega)
                  ·
                    exact bound98 n (by omega) (by omega)
    ·
      by_cases h3 : n ≤ 13847
      ·
        by_cases h4 : n ≤ 11738
        ·
          by_cases h5 : n ≤ 10709
          ·
            by_cases h6 : n ≤ 10109
            ·
              by_cases h7 : n ≤ 9811
              ·
                by_cases h8 : n ≤ 9641
                ·
                  exact bound99 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 9726
                  ·
                    exact bound100 n (by omega) (by omega)
                  ·
                    exact bound101 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 9911
                ·
                  exact bound102 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 10022
                  ·
                    exact bound103 n (by omega) (by omega)
                  ·
                    exact bound104 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 10415
              ·
                by_cases h8 : n ≤ 10202
                ·
                  exact bound105 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 10304
                  ·
                    exact bound106 n (by omega) (by omega)
                  ·
                    exact bound107 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 10511
                ·
                  exact bound108 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 10614
                  ·
                    exact bound109 n (by omega) (by omega)
                  ·
                    exact bound110 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 11267
            ·
              by_cases h7 : n ≤ 10992
              ·
                by_cases h8 : n ≤ 10804
                ·
                  exact bound111 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 10898
                  ·
                    exact bound112 n (by omega) (by omega)
                  ·
                    exact bound113 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 11087
                ·
                  exact bound114 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 11173
                  ·
                    exact bound115 n (by omega) (by omega)
                  ·
                    exact bound116 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 11488
              ·
                by_cases h8 : n ≤ 11345
                ·
                  exact bound117 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 11421
                  ·
                    exact bound118 n (by omega) (by omega)
                  ·
                    exact bound119 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 11631
                ·
                  by_cases h9 : n ≤ 11563
                  ·
                    exact bound120 n (by omega) (by omega)
                  ·
                    exact bound121 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 11689
                  ·
                    exact bound122 n (by omega) (by omega)
                  ·
                    exact bound123 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 12460
          ·
            by_cases h6 : n ≤ 12058
            ·
              by_cases h7 : n ≤ 11871
              ·
                by_cases h8 : n ≤ 11785
                ·
                  exact bound124 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 11825
                  ·
                    exact bound125 n (by omega) (by omega)
                  ·
                    exact bound126 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 11927
                ·
                  exact bound127 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 11984
                  ·
                    exact bound128 n (by omega) (by omega)
                  ·
                    exact bound129 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 12260
              ·
                by_cases h8 : n ≤ 12126
                ·
                  exact bound130 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 12201
                  ·
                    exact bound131 n (by omega) (by omega)
                  ·
                    exact bound132 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 12326
                ·
                  exact bound133 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 12393
                  ·
                    exact bound134 n (by omega) (by omega)
                  ·
                    exact bound135 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 13049
            ·
              by_cases h7 : n ≤ 12732
              ·
                by_cases h8 : n ≤ 12535
                ·
                  exact bound136 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 12620
                  ·
                    exact bound137 n (by omega) (by omega)
                  ·
                    exact bound138 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 12838
                ·
                  exact bound139 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 12944
                  ·
                    exact bound140 n (by omega) (by omega)
                  ·
                    exact bound141 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 13415
              ·
                by_cases h8 : n ≤ 13181
                ·
                  exact bound142 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 13307
                  ·
                    exact bound143 n (by omega) (by omega)
                  ·
                    exact bound144 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 13627
                ·
                  by_cases h9 : n ≤ 13521
                  ·
                    exact bound145 n (by omega) (by omega)
                  ·
                    exact bound146 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 13725
                  ·
                    exact bound147 n (by omega) (by omega)
                  ·
                    exact bound148 n (by omega) (by omega)
      ·
        by_cases h4 : n ≤ 16864
        ·
          by_cases h5 : n ≤ 14993
          ·
            by_cases h6 : n ≤ 14437
            ·
              by_cases h7 : n ≤ 14215
              ·
                by_cases h8 : n ≤ 13964
                ·
                  exact bound149 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 14089
                  ·
                    exact bound150 n (by omega) (by omega)
                  ·
                    exact bound151 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 14307
                ·
                  exact bound152 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 14378
                  ·
                    exact bound153 n (by omega) (by omega)
                  ·
                    exact bound154 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 14677
              ·
                by_cases h8 : n ≤ 14521
                ·
                  exact bound155 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 14591
                  ·
                    exact bound156 n (by omega) (by omega)
                  ·
                    exact bound157 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 14764
                ·
                  exact bound158 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 14869
                  ·
                    exact bound159 n (by omega) (by omega)
                  ·
                    exact bound160 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 15753
            ·
              by_cases h7 : n ≤ 15327
              ·
                by_cases h8 : n ≤ 15111
                ·
                  exact bound161 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 15220
                  ·
                    exact bound162 n (by omega) (by omega)
                  ·
                    exact bound163 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 15461
                ·
                  exact bound164 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 15614
                  ·
                    exact bound165 n (by omega) (by omega)
                  ·
                    exact bound166 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 16269
              ·
                by_cases h8 : n ≤ 15917
                ·
                  exact bound167 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 16092
                  ·
                    exact bound168 n (by omega) (by omega)
                  ·
                    exact bound169 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 16587
                ·
                  by_cases h9 : n ≤ 16437
                  ·
                    exact bound170 n (by omega) (by omega)
                  ·
                    exact bound171 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 16726
                  ·
                    exact bound172 n (by omega) (by omega)
                  ·
                    exact bound173 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 18603
          ·
            by_cases h6 : n ≤ 17644
            ·
              by_cases h7 : n ≤ 17230
              ·
                by_cases h8 : n ≤ 16976
                ·
                  exact bound174 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 17094
                  ·
                    exact bound175 n (by omega) (by omega)
                  ·
                    exact bound176 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 17368
                ·
                  exact bound177 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 17489
                  ·
                    exact bound178 n (by omega) (by omega)
                  ·
                    exact bound179 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 18091
              ·
                by_cases h8 : n ≤ 17793
                ·
                  exact bound180 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 17942
                  ·
                    exact bound181 n (by omega) (by omega)
                  ·
                    exact bound182 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 18249
                ·
                  exact bound183 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 18416
                  ·
                    exact bound184 n (by omega) (by omega)
                  ·
                    exact bound185 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 19363
            ·
              by_cases h7 : n ≤ 19071
              ·
                by_cases h8 : n ≤ 18792
                ·
                  exact bound186 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 18955
                  ·
                    exact bound187 n (by omega) (by omega)
                  ·
                    exact bound188 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 19173
                ·
                  exact bound189 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 19264
                  ·
                    exact bound190 n (by omega) (by omega)
                  ·
                    exact bound191 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 19688
              ·
                by_cases h8 : n ≤ 19436
                ·
                  exact bound192 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 19551
                  ·
                    exact bound193 n (by omega) (by omega)
                  ·
                    exact bound194 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 19930
                ·
                  by_cases h9 : n ≤ 19802
                  ·
                    exact bound195 n (by omega) (by omega)
                  ·
                    exact bound196 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 20051
                  ·
                    exact bound197 n (by omega) (by omega)
                  ·
                    exact bound198 n (by omega) (by omega)
  ·
    by_cases h2 : n ≤ 45027
    ·
      by_cases h3 : n ≤ 30227
      ·
        by_cases h4 : n ≤ 24740
        ·
          by_cases h5 : n ≤ 22079
          ·
            by_cases h6 : n ≤ 21105
            ·
              by_cases h7 : n ≤ 20680
              ·
                by_cases h8 : n ≤ 20358
                ·
                  exact bound199 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 20527
                  ·
                    exact bound200 n (by omega) (by omega)
                  ·
                    exact bound201 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 20814
                ·
                  exact bound202 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 20963
                  ·
                    exact bound203 n (by omega) (by omega)
                  ·
                    exact bound204 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 21558
              ·
                by_cases h8 : n ≤ 21246
                ·
                  exact bound205 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 21405
                  ·
                    exact bound206 n (by omega) (by omega)
                  ·
                    exact bound207 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 21719
                ·
                  exact bound208 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 21889
                  ·
                    exact bound209 n (by omega) (by omega)
                  ·
                    exact bound210 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 23322
            ·
              by_cases h7 : n ≤ 22687
              ·
                by_cases h8 : n ≤ 22281
                ·
                  exact bound211 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 22492
                  ·
                    exact bound212 n (by omega) (by omega)
                  ·
                    exact bound213 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 22871
                ·
                  exact bound214 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 23082
                  ·
                    exact bound215 n (by omega) (by omega)
                  ·
                    exact bound216 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 23939
              ·
                by_cases h8 : n ≤ 23548
                ·
                  exact bound217 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 23736
                  ·
                    exact bound218 n (by omega) (by omega)
                  ·
                    exact bound219 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 24188
                ·
                  exact bound220 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 24480
                  ·
                    exact bound221 n (by omega) (by omega)
                  ·
                    exact bound222 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 27273
          ·
            by_cases h6 : n ≤ 25937
            ·
              by_cases h7 : n ≤ 25342
              ·
                by_cases h8 : n ≤ 24951
                ·
                  exact bound223 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 25147
                  ·
                    exact bound224 n (by omega) (by omega)
                  ·
                    exact bound225 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 25547
                ·
                  exact bound226 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 25734
                  ·
                    exact bound227 n (by omega) (by omega)
                  ·
                    exact bound228 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 26573
              ·
                by_cases h8 : n ≤ 26143
                ·
                  exact bound229 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 26349
                  ·
                    exact bound230 n (by omega) (by omega)
                  ·
                    exact bound231 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 26791
                ·
                  exact bound232 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 27026
                  ·
                    exact bound233 n (by omega) (by omega)
                  ·
                    exact bound234 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 28542
            ·
              by_cases h7 : n ≤ 27891
              ·
                by_cases h8 : n ≤ 27502
                ·
                  exact bound235 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 27703
                  ·
                    exact bound236 n (by omega) (by omega)
                  ·
                    exact bound237 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 28105
                ·
                  exact bound238 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 28341
                  ·
                    exact bound239 n (by omega) (by omega)
                  ·
                    exact bound240 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 29244
              ·
                by_cases h8 : n ≤ 28740
                ·
                  exact bound241 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 29002
                  ·
                    exact bound242 n (by omega) (by omega)
                  ·
                    exact bound243 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 29773
                ·
                  by_cases h9 : n ≤ 29512
                  ·
                    exact bound244 n (by omega) (by omega)
                  ·
                    exact bound245 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 30015
                  ·
                    exact bound246 n (by omega) (by omega)
                  ·
                    exact bound247 n (by omega) (by omega)
      ·
        by_cases h4 : n ≤ 36561
        ·
          by_cases h5 : n ≤ 32749
          ·
            by_cases h6 : n ≤ 31470
            ·
              by_cases h7 : n ≤ 30847
              ·
                by_cases h8 : n ≤ 30455
                ·
                  exact bound248 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 30657
                  ·
                    exact bound249 n (by omega) (by omega)
                  ·
                    exact bound250 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 31044
                ·
                  exact bound251 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 31243
                  ·
                    exact bound252 n (by omega) (by omega)
                  ·
                    exact bound253 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 32103
              ·
                by_cases h8 : n ≤ 31682
                ·
                  exact bound254 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 31901
                  ·
                    exact bound255 n (by omega) (by omega)
                  ·
                    exact bound256 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 32302
                ·
                  exact bound257 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 32502
                  ·
                    exact bound258 n (by omega) (by omega)
                  ·
                    exact bound259 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 34420
            ·
              by_cases h7 : n ≤ 33527
              ·
                by_cases h8 : n ≤ 33001
                ·
                  exact bound260 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 33272
                  ·
                    exact bound261 n (by omega) (by omega)
                  ·
                    exact bound262 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 33799
                ·
                  exact bound263 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 34130
                  ·
                    exact bound264 n (by omega) (by omega)
                  ·
                    exact bound265 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 35380
              ·
                by_cases h8 : n ≤ 34734
                ·
                  exact bound266 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 35070
                  ·
                    exact bound267 n (by omega) (by omega)
                  ·
                    exact bound268 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 35987
                ·
                  by_cases h9 : n ≤ 35697
                  ·
                    exact bound269 n (by omega) (by omega)
                  ·
                    exact bound270 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 36274
                  ·
                    exact bound271 n (by omega) (by omega)
                  ·
                    exact bound272 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 40388
          ·
            by_cases h6 : n ≤ 38467
            ·
              by_cases h7 : n ≤ 37503
              ·
                by_cases h8 : n ≤ 36848
                ·
                  exact bound273 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 37173
                  ·
                    exact bound274 n (by omega) (by omega)
                  ·
                    exact bound275 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 37833
                ·
                  exact bound276 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 38173
                  ·
                    exact bound277 n (by omega) (by omega)
                  ·
                    exact bound278 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 39386
              ·
                by_cases h8 : n ≤ 38784
                ·
                  exact bound279 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 39095
                  ·
                    exact bound280 n (by omega) (by omega)
                  ·
                    exact bound281 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 39733
                ·
                  exact bound282 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 40057
                  ·
                    exact bound283 n (by omega) (by omega)
                  ·
                    exact bound284 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 42246
            ·
              by_cases h7 : n ≤ 41262
              ·
                by_cases h8 : n ≤ 40692
                ·
                  exact bound285 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 40964
                  ·
                    exact bound286 n (by omega) (by omega)
                  ·
                    exact bound287 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 41601
                ·
                  exact bound288 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 41906
                  ·
                    exact bound289 n (by omega) (by omega)
                  ·
                    exact bound290 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 43494
              ·
                by_cases h8 : n ≤ 42629
                ·
                  exact bound291 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 43036
                  ·
                    exact bound292 n (by omega) (by omega)
                  ·
                    exact bound293 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 44241
                ·
                  by_cases h9 : n ≤ 43881
                  ·
                    exact bound294 n (by omega) (by omega)
                  ·
                    exact bound295 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 44637
                  ·
                    exact bound296 n (by omega) (by omega)
                  ·
                    exact bound297 n (by omega) (by omega)
    ·
      by_cases h3 : n ≤ 67401
      ·
        by_cases h4 : n ≤ 54608
        ·
          by_cases h5 : n ≤ 49296
          ·
            by_cases h6 : n ≤ 47276
            ·
              by_cases h7 : n ≤ 46201
              ·
                by_cases h8 : n ≤ 45437
                ·
                  exact bound298 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 45829
                  ·
                    exact bound299 n (by omega) (by omega)
                  ·
                    exact bound300 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 46560
                ·
                  exact bound301 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 46900
                  ·
                    exact bound302 n (by omega) (by omega)
                  ·
                    exact bound303 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 48269
              ·
                by_cases h8 : n ≤ 47578
                ·
                  exact bound304 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 47912
                  ·
                    exact bound305 n (by omega) (by omega)
                  ·
                    exact bound306 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 48599
                ·
                  exact bound307 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 48947
                  ·
                    exact bound308 n (by omega) (by omega)
                  ·
                    exact bound309 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 51657
            ·
              by_cases h7 : n ≤ 50470
              ·
                by_cases h8 : n ≤ 49675
                ·
                  exact bound310 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 50067
                  ·
                    exact bound311 n (by omega) (by omega)
                  ·
                    exact bound312 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 50895
                ·
                  exact bound313 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 51283
                  ·
                    exact bound314 n (by omega) (by omega)
                  ·
                    exact bound315 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 52917
              ·
                by_cases h8 : n ≤ 52079
                ·
                  exact bound316 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 52517
                  ·
                    exact bound317 n (by omega) (by omega)
                  ·
                    exact bound318 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 53759
                ·
                  by_cases h9 : n ≤ 53323
                  ·
                    exact bound319 n (by omega) (by omega)
                  ·
                    exact bound320 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 54180
                  ·
                    exact bound321 n (by omega) (by omega)
                  ·
                    exact bound322 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 60570
          ·
            by_cases h6 : n ≤ 57232
            ·
              by_cases h7 : n ≤ 55891
              ·
                by_cases h8 : n ≤ 55058
                ·
                  exact bound323 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 55490
                  ·
                    exact bound324 n (by omega) (by omega)
                  ·
                    exact bound325 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 56329
                ·
                  exact bound326 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 56761
                  ·
                    exact bound327 n (by omega) (by omega)
                  ·
                    exact bound328 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 58873
              ·
                by_cases h8 : n ≤ 57778
                ·
                  exact bound329 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 58311
                  ·
                    exact bound330 n (by omega) (by omega)
                  ·
                    exact bound331 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 59389
                ·
                  exact bound332 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 59981
                  ·
                    exact bound333 n (by omega) (by omega)
                  ·
                    exact bound334 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 63763
            ·
              by_cases h7 : n ≤ 62222
              ·
                by_cases h8 : n ≤ 61110
                ·
                  exact bound335 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 61665
                  ·
                    exact bound336 n (by omega) (by omega)
                  ·
                    exact bound337 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 62790
                ·
                  exact bound338 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 63309
                  ·
                    exact bound339 n (by omega) (by omega)
                  ·
                    exact bound340 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 65361
              ·
                by_cases h8 : n ≤ 64342
                ·
                  exact bound341 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 64883
                  ·
                    exact bound342 n (by omega) (by omega)
                  ·
                    exact bound343 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 66416
                ·
                  by_cases h9 : n ≤ 65852
                  ·
                    exact bound344 n (by omega) (by omega)
                  ·
                    exact bound345 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 66916
                  ·
                    exact bound346 n (by omega) (by omega)
                  ·
                    exact bound347 n (by omega) (by omega)
      ·
        by_cases h4 : n ≤ 81753
        ·
          by_cases h5 : n ≤ 73830
          ·
            by_cases h6 : n ≤ 70499
            ·
              by_cases h7 : n ≤ 69004
              ·
                by_cases h8 : n ≤ 67914
                ·
                  exact bound348 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 68482
                  ·
                    exact bound349 n (by omega) (by omega)
                  ·
                    exact bound350 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 69522
                ·
                  exact bound351 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 70051
                  ·
                    exact bound352 n (by omega) (by omega)
                  ·
                    exact bound353 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 72087
              ·
                by_cases h8 : n ≤ 70991
                ·
                  exact bound354 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 71507
                  ·
                    exact bound355 n (by omega) (by omega)
                  ·
                    exact bound356 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 72674
                ·
                  exact bound357 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 73262
                  ·
                    exact bound358 n (by omega) (by omega)
                  ·
                    exact bound359 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 77390
            ·
              by_cases h7 : n ≤ 75593
              ·
                by_cases h8 : n ≤ 74396
                ·
                  exact bound360 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 74983
                  ·
                    exact bound361 n (by omega) (by omega)
                  ·
                    exact bound362 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 76206
                ·
                  exact bound363 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 76809
                  ·
                    exact bound364 n (by omega) (by omega)
                  ·
                    exact bound365 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 79252
              ·
                by_cases h8 : n ≤ 77991
                ·
                  exact bound366 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 78635
                  ·
                    exact bound367 n (by omega) (by omega)
                  ·
                    exact bound368 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 80439
                ·
                  by_cases h9 : n ≤ 79837
                  ·
                    exact bound369 n (by omega) (by omega)
                  ·
                    exact bound370 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 81054
                  ·
                    exact bound371 n (by omega) (by omega)
                  ·
                    exact bound372 n (by omega) (by omega)
        ·
          by_cases h5 : n ≤ 89925
          ·
            by_cases h6 : n ≤ 85965
            ·
              by_cases h7 : n ≤ 83856
              ·
                by_cases h8 : n ≤ 82450
                ·
                  exact bound373 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 83147
                  ·
                    exact bound374 n (by omega) (by omega)
                  ·
                    exact bound375 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 84545
                ·
                  exact bound376 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 85263
                  ·
                    exact bound377 n (by omega) (by omega)
                  ·
                    exact bound378 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 87989
              ·
                by_cases h8 : n ≤ 86623
                ·
                  exact bound379 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 87320
                  ·
                    exact bound380 n (by omega) (by omega)
                  ·
                    exact bound381 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 88708
                ·
                  exact bound382 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 89287
                  ·
                    exact bound383 n (by omega) (by omega)
                  ·
                    exact bound384 n (by omega) (by omega)
          ·
            by_cases h6 : n ≤ 94324
            ·
              by_cases h7 : n ≤ 92038
              ·
                by_cases h8 : n ≤ 90611
                ·
                  exact bound385 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 91323
                  ·
                    exact bound386 n (by omega) (by omega)
                  ·
                    exact bound387 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 92722
                ·
                  exact bound388 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 93497
                  ·
                    exact bound389 n (by omega) (by omega)
                  ·
                    exact bound390 n (by omega) (by omega)
            ·
              by_cases h7 : n ≤ 96785
              ·
                by_cases h8 : n ≤ 95094
                ·
                  exact bound391 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 95910
                  ·
                    exact bound392 n (by omega) (by omega)
                  ·
                    exact bound393 n (by omega) (by omega)
              ·
                by_cases h8 : n ≤ 98482
                ·
                  by_cases h9 : n ≤ 97644
                  ·
                    exact bound394 n (by omega) (by omega)
                  ·
                    exact bound395 n (by omega) (by omega)
                ·
                  by_cases h9 : n ≤ 99286
                  ·
                    exact bound396 n (by omega) (by omega)
                  ·
                    exact bound397 n (by omega) (by omega)
