import Mathlib

/-!
# Paired-square candidates for Erdős 396

`OMA.PellWindow.paired_square_exclusion` rules out every endpoint `18 ≤ n < 10^90`
in either of two families: `8n+1` and `24n−47` square, or `24n+1` and `120n−191`
square. These families were proposed on the Left to Solve problem board. Pell descent
is exhaustive over the interval. The finite search checks an explicit deficient prime
at every candidate using Kummer's carry count and recursive Lucas primality certificates.

The source uses Mathlib alone, at the formal-conjectures project's pinned toolchain.
-/

/-! Exhaustive parametrization of the two paired-square families in the width-18 search. -/
namespace OMA.PellWindow

abbrev Point := ℤ × ℤ

def next (a b d : ℤ) (s : Point) : Point := (a*s.1+d*b*s.2, b*s.1+a*s.2)

def orbit (a b d : ℤ) (s : Point) : ℕ → Point
  | 0 => s
  | j+1 => next a b d (orbit a b d s j)

def IsSeed (a b d k : ℤ) (s : Point) : Prop :=
  0 ≤ s.1 ∧ 0 < s.2 ∧ s.1^2+k=d*s.2^2 ∧ a*s.1 < d*b*s.2

/-- Inverse Pell descent terminates in a seed with nonnegative coordinates. -/
theorem reach (a b d k : ℤ) (ha : 2 ≤ a) (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (hu : a^2=d*b^2+1) (y z : ℤ) (hy : 0 < y) (hz : 0 ≤ z) (hn : z^2+k=d*y^2) :
    ∃ s : Point, ∃ j : ℕ, IsSeed a b d k s ∧ orbit a b d s j=(z,y) := by
  by_cases h : a*z < d*b*y
  · exact ⟨(z,y), 0, ⟨hz,hy,hn,h⟩,rfl⟩
  let u := a*z-d*b*y
  let v := a*y-b*z
  have hu0 : 0 ≤ u := by dsimp [u]; omega
  have hv0 : 0 < v := by
    have hs : (a*y)^2=(b*z)^2+y^2+b^2*k := by
      linear_combination y^2*hu-b^2*hn
    have hless : (b*z)^2 < (a*y)^2 := by nlinarith only [hs,sq_pos_of_pos hy,mul_pos (sq_pos_of_pos hb) hk]
    dsimp [v]
    have hay : 0 ≤ a*y := by positivity
    nlinarith only [hless,hay,mul_nonneg hb.le hz, sq_nonneg (a*y-b*z)]
  have hvy : v < y := by
    have hscale := mul_le_mul_of_nonneg_left (le_of_not_gt h) hb.le
    have heq : a*(a*y)=d*b*b*y+y := by linear_combination y*hu
    have hgap : y < a*y := by nlinarith only [mul_nonneg (show 0 ≤ a-2 by omega) hy.le,hy]
    have hj : a*(a*y) < a*(b*z+y) := by nlinarith only [heq,hscale,hgap]
    have := (mul_lt_mul_iff_right₀ (by omega : 0 < a)).mp hj
    dsimp [v]; omega
  have hnorm : u^2+k=d*v^2 := by
    dsimp only [u,v]
    linear_combination (z^2-d*y^2)*hu+hn
  have hstep : next a b d (u,v)=(z,y) := by
    apply Prod.ext
    · dsimp [next,u,v]; linear_combination z*hu
    · dsimp [next,u,v]; linear_combination y*hu
  obtain ⟨s,j,hs,hj⟩ := reach a b d k ha hb hd hk hu v u hv0 hu0 hnorm
  exact ⟨s,j+1,hs,by rw [orbit,hj,hstep]⟩
termination_by y.toNat
decreasing_by omega

/-- The inverse step at a seed bounds both its coordinates. -/
theorem seed_bounds {a b d k : ℤ} (ha : 0 < a)
    (hk : 0 < k) (hu : a^2=d*b^2+1) {s : Point} (hs : IsSeed a b d k s) :
    d*s.2^2 < a^2*k ∧ s.1^2 < d*s.2^2 := by
  obtain ⟨hz,hy,hn,ht⟩ := hs
  have h1 := mul_self_lt_mul_self (mul_nonneg ha.le hz) ht
  have h2 : (d*b*s.2)^2-(a*s.1)^2 = a^2*k-d*s.2^2 := by
    linear_combination (-d*s.2^2)*hu-a^2*hn
  constructor
  · nlinarith only [h1,h2]
  · linarith only [hn,hk]

end OMA.PellWindow

namespace OMA.PellWindow

/-- The second coordinate grows at least geometrically in the forward orbit. -/
theorem growth (a b d : ℤ) (ha : 2 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (s : Point)
    (hz : 0 ≤ s.1) (hy : 1 ≤ s.2) (j : ℕ) :
    0 ≤ (orbit a b d s j).1 ∧ (2:ℤ)^j ≤ (orbit a b d s j).2 := by
  induction j with
  | zero => exact ⟨hz,by simpa [orbit] using hy⟩
  | succ j ih =>
    obtain ⟨hzj,hyj⟩ := ih
    have hpos : 0 ≤ (orbit a b d s j).2 := le_trans (by positivity) hyj
    change 0 ≤ a*_+d*b*_ ∧ _ ≤ b*(orbit a b d s j).1+a*(orbit a b d s j).2
    constructor
    · positivity
    · rw [pow_succ]; nlinarith only [mul_nonneg hb hzj,mul_nonneg (show 0 ≤ a-2 by omega) hpos,hyj]

/-- Every relevant seed fits in the rectangle 0 ≤ z < 150, 0 ≤ y < 60.
The finite arithmetic implication is evaluated only on this rectangle. -/
theorem seeds_three {s : Point} (hs : IsSeed 2 1 3 50 s) : s=(5,5) := by
  obtain ⟨hx,hy⟩ := seed_bounds (by decide) (by decide) (by decide) hs
  obtain ⟨hz,hsY,hn,ht⟩ := hs
  have hyb : s.2 < 9 := by nlinarith only [hx,hsY, sq_nonneg (s.2-9)]
  have hzb : s.1 < 15 := by nlinarith only [hy,hx,hz,sq_nonneg (s.1-15)]
  have check : ∀ y : Fin 9, ∀ z : Fin 15, IsSeed 2 1 3 50 (z.val,y.val) →
      (z.val:ℤ)=5 ∧ (y.val:ℤ)=5 := by
    unfold IsSeed; decide +kernel
  have hv := check ⟨s.2.toNat,by omega⟩ ⟨s.1.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg hsY.le] at hv
  obtain ⟨h1,h2⟩ := hv ⟨hz,hsY,hn,ht⟩
  exact Prod.ext h1 h2

theorem seeds_five {s : Point} (hs : IsSeed 9 4 5 196 s) :
    s=(7,7) ∨ s=(28,14) ∨ s=(77,35) := by
  obtain ⟨hx,hy⟩ := seed_bounds (by decide) (by decide) (by decide) hs
  obtain ⟨hz,hsY,hn,ht⟩ := hs
  have hyb : s.2 < 57 := by nlinarith only [hx,hsY,sq_nonneg (s.2-57)]
  have hzb : s.1 < 127 := by nlinarith only [hy,hx,hz,sq_nonneg (s.1-127)]
  have check : ∀ y : Fin 57, ∀ z : Fin 127, IsSeed 9 4 5 196 (z.val,y.val) →
      (z.val:ℤ)=7 ∧ (y.val:ℤ)=7 ∨ (z.val:ℤ)=28 ∧ (y.val:ℤ)=14 ∨ (z.val:ℤ)=77 ∧ (y.val:ℤ)=35 := by
    unfold IsSeed; decide +kernel
  have hv := check ⟨s.2.toNat,by omega⟩ ⟨s.1.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg hsY.le] at hv
  rcases hv ⟨hz,hsY,hn,ht⟩ with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Or.inl (Prod.ext x y))
  · exact Or.inr (Or.inr (Prod.ext x y))

end OMA.PellWindow

/-! Lucas certificates for the primes used in the paired-square exclusions. The repeated-squaring
checker and its soundness theorem are from the merged open-math-agents proof
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.lean. -/
namespace OMA.PellPrimes
/-- Modular exponentiation by repeated squaring, with a fuel argument for structural recursion:
`pw m f b e = b ^ e % m` as soon as `e < 2 ^ f`. -/
def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pw m f (b * b % m) (e / 2) * b % m
    else pw m f (b * b % m) (e / 2)

theorem pw_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pw m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pw]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key := ih (b * b % m) (e / 2) he2
    have hpow : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    by_cases h0 : e = 0
    · subst h0
      simp [pw]
    · by_cases h1 : e % 2 = 1
      · have hsplit : e = 2 * (e / 2) + 1 := by omega
        simp only [pw, h0, h1, if_false, if_true, key, hpow]
        conv_rhs => rw [hsplit, pow_succ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hsplit : e = 2 * (e / 2) := by omega
        simp only [pw, h0, h1, if_false, key, hpow]
        rw [← hsplit]

/-- A Lucas certificate: `p - 1` is the product of the list `L`, `a` has order dividing `p - 1`,
and `a ^ ((p - 1) / q) ≠ 1` for every `q` in `L`. All computations are modulo `p`. -/
def cert (p a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < p) && (p - 1 == L.prod) && (pw p p a (p - 1) == 1) &&
    L.all (fun q => pw p p a ((p - 1) / q) != 1)

theorem prime_of_cert (p a : ℕ) (L : List ℕ) (hc : cert p a L = true)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have hfuel : ∀ e, e ≤ p - 1 → pw p p a e = a ^ e % p := fun e he =>
    pw_spec p p a e (lt_of_le_of_lt he (lt_of_lt_of_le (by omega) p.lt_two_pow_self.le))
  have hcast : ∀ e, (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
    intro e
    rw [ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast, ← hfuel _ le_rfl, hfull, Nat.cast_one]
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have h1 := hall q hx
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [hcast, ← hfuel _ hle] at h
    have hlt : pw p p a ((p - 1) / q) < p := by
      rw [hfuel _ hle]
      exact Nat.mod_lt _ (by omega)
    have h2 := (ZMod.natCast_eq_natCast_iff' (pw p p a ((p - 1) / q)) 1 p).mp (by rw [h, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h2
    exact h1 h2


end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_2 : Nat.Prime 2 := by norm_num
theorem p_3 : Nat.Prime 3 := by norm_num
theorem p_5 : Nat.Prime 5 := by norm_num
theorem p_7 : Nat.Prime 7 := by norm_num
theorem p_11 : Nat.Prime 11 := by norm_num
theorem p_13 : Nat.Prime 13 := by norm_num
theorem p_17 : Nat.Prime 17 := by norm_num
theorem p_19 : Nat.Prime 19 := by norm_num
theorem p_23 : Nat.Prime 23 := by norm_num
theorem p_29 : Nat.Prime 29 := by norm_num
theorem p_31 : Nat.Prime 31 := by norm_num
theorem p_37 : Nat.Prime 37 := by norm_num
theorem p_41 : Nat.Prime 41 := by norm_num
theorem p_43 : Nat.Prime 43 := by norm_num
theorem p_47 : Nat.Prime 47 := by norm_num
theorem p_53 : Nat.Prime 53 := by norm_num
theorem p_59 : Nat.Prime 59 := by norm_num
theorem p_61 : Nat.Prime 61 := by norm_num
theorem p_67 : Nat.Prime 67 := by norm_num
theorem p_71 : Nat.Prime 71 := by norm_num
theorem p_73 : Nat.Prime 73 := by norm_num
theorem p_79 : Nat.Prime 79 := by norm_num
theorem p_83 : Nat.Prime 83 := by norm_num
theorem p_89 : Nat.Prime 89 := by norm_num
theorem p_97 : Nat.Prime 97 := by norm_num
theorem p_101 : Nat.Prime 101 := by norm_num
theorem p_103 : Nat.Prime 103 := by norm_num
theorem p_107 : Nat.Prime 107 := by norm_num
theorem p_109 : Nat.Prime 109 := by norm_num
theorem p_113 : Nat.Prime 113 := by norm_num
theorem p_127 : Nat.Prime 127 := by norm_num
theorem p_131 : Nat.Prime 131 := by norm_num
theorem p_137 : Nat.Prime 137 := by norm_num
theorem p_139 : Nat.Prime 139 := by norm_num
theorem p_149 : Nat.Prime 149 := by norm_num
theorem p_151 : Nat.Prime 151 := by norm_num
theorem p_157 : Nat.Prime 157 := by norm_num
theorem p_163 : Nat.Prime 163 := by norm_num
theorem p_167 : Nat.Prime 167 := by norm_num
theorem p_173 : Nat.Prime 173 := by norm_num
theorem p_179 : Nat.Prime 179 := by norm_num
theorem p_181 : Nat.Prime 181 := by norm_num
theorem p_191 : Nat.Prime 191 := by norm_num
theorem p_193 : Nat.Prime 193 := by norm_num
theorem p_199 : Nat.Prime 199 := by norm_num
theorem p_211 : Nat.Prime 211 := by norm_num
theorem p_223 : Nat.Prime 223 := by norm_num
theorem p_227 : Nat.Prime 227 := by norm_num
theorem p_229 : Nat.Prime 229 := by norm_num
theorem p_233 : Nat.Prime 233 := by norm_num
theorem p_239 : Nat.Prime 239 := by norm_num
theorem p_241 : Nat.Prime 241 := by norm_num
theorem p_257 : Nat.Prime 257 := by norm_num
theorem p_263 : Nat.Prime 263 := by norm_num
theorem p_269 : Nat.Prime 269 := by norm_num
theorem p_271 : Nat.Prime 271 := by norm_num
theorem p_277 : Nat.Prime 277 := by norm_num
theorem p_281 : Nat.Prime 281 := by norm_num
theorem p_283 : Nat.Prime 283 := by norm_num
theorem p_293 : Nat.Prime 293 := by norm_num
theorem p_307 : Nat.Prime 307 := by norm_num
theorem p_311 : Nat.Prime 311 := by norm_num
theorem p_313 : Nat.Prime 313 := by norm_num
theorem p_317 : Nat.Prime 317 := by norm_num
theorem p_331 : Nat.Prime 331 := by norm_num
theorem p_337 : Nat.Prime 337 := by norm_num
theorem p_347 : Nat.Prime 347 := by norm_num
theorem p_349 : Nat.Prime 349 := by norm_num
theorem p_353 : Nat.Prime 353 := by norm_num
theorem p_359 : Nat.Prime 359 := by norm_num
theorem p_367 : Nat.Prime 367 := by norm_num
theorem p_373 : Nat.Prime 373 := by norm_num
theorem p_379 : Nat.Prime 379 := by norm_num
theorem p_389 : Nat.Prime 389 := by norm_num
theorem p_397 : Nat.Prime 397 := by norm_num
theorem p_409 : Nat.Prime 409 := by norm_num
theorem p_419 : Nat.Prime 419 := by norm_num
theorem p_421 : Nat.Prime 421 := by norm_num
theorem p_433 : Nat.Prime 433 := by norm_num
theorem p_443 : Nat.Prime 443 := by norm_num
theorem p_449 : Nat.Prime 449 := by norm_num
theorem p_457 : Nat.Prime 457 := by norm_num
theorem p_461 : Nat.Prime 461 := by norm_num
theorem p_463 : Nat.Prime 463 := by norm_num
theorem p_467 : Nat.Prime 467 := by norm_num
theorem p_479 : Nat.Prime 479 := by norm_num
theorem p_487 : Nat.Prime 487 := by norm_num
theorem p_491 : Nat.Prime 491 := by norm_num
theorem p_499 : Nat.Prime 499 := by norm_num
theorem p_503 : Nat.Prime 503 := by norm_num
theorem p_523 : Nat.Prime 523 := by norm_num
theorem p_547 : Nat.Prime 547 := by norm_num
theorem p_557 : Nat.Prime 557 := by norm_num
theorem p_563 : Nat.Prime 563 := by norm_num
theorem p_571 : Nat.Prime 571 := by norm_num
theorem p_577 : Nat.Prime 577 := by norm_num
theorem p_587 : Nat.Prime 587 := by norm_num
theorem p_601 : Nat.Prime 601 := by norm_num
theorem p_607 : Nat.Prime 607 := by norm_num
theorem p_613 : Nat.Prime 613 := by norm_num
theorem p_619 : Nat.Prime 619 := by norm_num
theorem p_631 : Nat.Prime 631 := by norm_num
theorem p_643 : Nat.Prime 643 := by norm_num
theorem p_647 : Nat.Prime 647 := by norm_num
theorem p_653 : Nat.Prime 653 := by norm_num
theorem p_659 : Nat.Prime 659 := by norm_num
theorem p_661 : Nat.Prime 661 := by norm_num
theorem p_673 : Nat.Prime 673 := by norm_num
theorem p_691 : Nat.Prime 691 := by norm_num
theorem p_701 : Nat.Prime 701 := by norm_num
theorem p_719 : Nat.Prime 719 := by norm_num
theorem p_733 : Nat.Prime 733 := by norm_num
theorem p_743 : Nat.Prime 743 := by norm_num
theorem p_757 : Nat.Prime 757 := by norm_num
theorem p_761 : Nat.Prime 761 := by norm_num
theorem p_769 : Nat.Prime 769 := by norm_num
theorem p_773 : Nat.Prime 773 := by norm_num
theorem p_809 : Nat.Prime 809 := by norm_num
theorem p_821 : Nat.Prime 821 := by norm_num
theorem p_823 : Nat.Prime 823 := by norm_num
theorem p_853 : Nat.Prime 853 := by norm_num
theorem p_887 : Nat.Prime 887 := by norm_num
theorem p_911 : Nat.Prime 911 := by norm_num
theorem p_929 : Nat.Prime 929 := by norm_num
theorem p_937 : Nat.Prime 937 := by norm_num
theorem p_953 : Nat.Prime 953 := by norm_num
theorem p_971 : Nat.Prime 971 := by norm_num
theorem p_977 : Nat.Prime 977 := by norm_num
theorem p_983 : Nat.Prime 983 := by norm_num
theorem p_991 : Nat.Prime 991 := by norm_num
theorem p_997 : Nat.Prime 997 := by norm_num
theorem p_1021 : Nat.Prime 1021 :=
  prime_of_cert _ 10 [2, 2, 3, 5, 17] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17])

theorem p_1039 : Nat.Prime 1039 :=
  prime_of_cert _ 3 [2, 3, 173] (by decide +kernel) (by simp [p_2, p_3, p_173])

theorem p_1049 : Nat.Prime 1049 :=
  prime_of_cert _ 3 [2, 2, 2, 131] (by decide +kernel) (by simp [p_2, p_131])

theorem p_1063 : Nat.Prime 1063 :=
  prime_of_cert _ 3 [2, 3, 3, 59] (by decide +kernel) (by simp [p_2, p_3, p_59])

theorem p_1087 : Nat.Prime 1087 :=
  prime_of_cert _ 3 [2, 3, 181] (by decide +kernel) (by simp [p_2, p_3, p_181])

theorem p_1103 : Nat.Prime 1103 :=
  prime_of_cert _ 5 [2, 19, 29] (by decide +kernel) (by simp [p_2, p_19, p_29])

theorem p_1117 : Nat.Prime 1117 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 31] (by decide +kernel) (by simp [p_2, p_3, p_31])

theorem p_1123 : Nat.Prime 1123 :=
  prime_of_cert _ 2 [2, 3, 11, 17] (by decide +kernel) (by simp [p_2, p_3, p_11, p_17])

theorem p_1129 : Nat.Prime 1129 :=
  prime_of_cert _ 11 [2, 2, 2, 3, 47] (by decide +kernel) (by simp [p_2, p_3, p_47])

theorem p_1153 : Nat.Prime 1153 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide +kernel) (by simp [p_2, p_3])

theorem p_1181 : Nat.Prime 1181 :=
  prime_of_cert _ 7 [2, 2, 5, 59] (by decide +kernel) (by simp [p_2, p_5, p_59])

theorem p_1193 : Nat.Prime 1193 :=
  prime_of_cert _ 3 [2, 2, 2, 149] (by decide +kernel) (by simp [p_2, p_149])

theorem p_1213 : Nat.Prime 1213 :=
  prime_of_cert _ 2 [2, 2, 3, 101] (by decide +kernel) (by simp [p_2, p_3, p_101])

theorem p_1303 : Nat.Prime 1303 :=
  prime_of_cert _ 6 [2, 3, 7, 31] (by decide +kernel) (by simp [p_2, p_3, p_7, p_31])

theorem p_1319 : Nat.Prime 1319 :=
  prime_of_cert _ 13 [2, 659] (by decide +kernel) (by simp [p_2, p_659])

theorem p_1327 : Nat.Prime 1327 :=
  prime_of_cert _ 3 [2, 3, 13, 17] (by decide +kernel) (by simp [p_2, p_3, p_13, p_17])

theorem p_1361 : Nat.Prime 1361 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 5, 17] (by decide +kernel) (by simp [p_2, p_5, p_17])

theorem p_1399 : Nat.Prime 1399 :=
  prime_of_cert _ 13 [2, 3, 233] (by decide +kernel) (by simp [p_2, p_3, p_233])

theorem p_1409 : Nat.Prime 1409 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 11] (by decide +kernel) (by simp [p_2, p_11])

theorem p_1423 : Nat.Prime 1423 :=
  prime_of_cert _ 3 [2, 3, 3, 79] (by decide +kernel) (by simp [p_2, p_3, p_79])

theorem p_1427 : Nat.Prime 1427 :=
  prime_of_cert _ 2 [2, 23, 31] (by decide +kernel) (by simp [p_2, p_23, p_31])

theorem p_1433 : Nat.Prime 1433 :=
  prime_of_cert _ 3 [2, 2, 2, 179] (by decide +kernel) (by simp [p_2, p_179])

theorem p_1447 : Nat.Prime 1447 :=
  prime_of_cert _ 3 [2, 3, 241] (by decide +kernel) (by simp [p_2, p_3, p_241])

theorem p_1451 : Nat.Prime 1451 :=
  prime_of_cert _ 2 [2, 5, 5, 29] (by decide +kernel) (by simp [p_2, p_5, p_29])

theorem p_1487 : Nat.Prime 1487 :=
  prime_of_cert _ 5 [2, 743] (by decide +kernel) (by simp [p_2, p_743])

theorem p_1493 : Nat.Prime 1493 :=
  prime_of_cert _ 2 [2, 2, 373] (by decide +kernel) (by simp [p_2, p_373])

theorem p_1499 : Nat.Prime 1499 :=
  prime_of_cert _ 2 [2, 7, 107] (by decide +kernel) (by simp [p_2, p_7, p_107])

theorem p_1511 : Nat.Prime 1511 :=
  prime_of_cert _ 11 [2, 5, 151] (by decide +kernel) (by simp [p_2, p_5, p_151])

theorem p_1531 : Nat.Prime 1531 :=
  prime_of_cert _ 2 [2, 3, 3, 5, 17] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17])

theorem p_1543 : Nat.Prime 1543 :=
  prime_of_cert _ 5 [2, 3, 257] (by decide +kernel) (by simp [p_2, p_3, p_257])

theorem p_1549 : Nat.Prime 1549 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 43] (by decide +kernel) (by simp [p_2, p_3, p_43])

theorem p_1553 : Nat.Prime 1553 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 97] (by decide +kernel) (by simp [p_2, p_97])

theorem p_1559 : Nat.Prime 1559 :=
  prime_of_cert _ 19 [2, 19, 41] (by decide +kernel) (by simp [p_2, p_19, p_41])

theorem p_1571 : Nat.Prime 1571 :=
  prime_of_cert _ 2 [2, 5, 157] (by decide +kernel) (by simp [p_2, p_5, p_157])

theorem p_1579 : Nat.Prime 1579 :=
  prime_of_cert _ 3 [2, 3, 263] (by decide +kernel) (by simp [p_2, p_3, p_263])

theorem p_1583 : Nat.Prime 1583 :=
  prime_of_cert _ 5 [2, 7, 113] (by decide +kernel) (by simp [p_2, p_7, p_113])

theorem p_1609 : Nat.Prime 1609 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 67] (by decide +kernel) (by simp [p_2, p_3, p_67])

theorem p_1613 : Nat.Prime 1613 :=
  prime_of_cert _ 3 [2, 2, 13, 31] (by decide +kernel) (by simp [p_2, p_13, p_31])

theorem p_1619 : Nat.Prime 1619 :=
  prime_of_cert _ 2 [2, 809] (by decide +kernel) (by simp [p_2, p_809])

theorem p_1621 : Nat.Prime 1621 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 3, 3, 5] (by decide +kernel) (by simp [p_2, p_3, p_5])

theorem p_1637 : Nat.Prime 1637 :=
  prime_of_cert _ 2 [2, 2, 409] (by decide +kernel) (by simp [p_2, p_409])

theorem p_1667 : Nat.Prime 1667 :=
  prime_of_cert _ 2 [2, 7, 7, 17] (by decide +kernel) (by simp [p_2, p_7, p_17])

theorem p_1669 : Nat.Prime 1669 :=
  prime_of_cert _ 2 [2, 2, 3, 139] (by decide +kernel) (by simp [p_2, p_3, p_139])

theorem p_1699 : Nat.Prime 1699 :=
  prime_of_cert _ 3 [2, 3, 283] (by decide +kernel) (by simp [p_2, p_3, p_283])

theorem p_1733 : Nat.Prime 1733 :=
  prime_of_cert _ 2 [2, 2, 433] (by decide +kernel) (by simp [p_2, p_433])

theorem p_1747 : Nat.Prime 1747 :=
  prime_of_cert _ 2 [2, 3, 3, 97] (by decide +kernel) (by simp [p_2, p_3, p_97])

theorem p_1759 : Nat.Prime 1759 :=
  prime_of_cert _ 6 [2, 3, 293] (by decide +kernel) (by simp [p_2, p_3, p_293])

theorem p_1777 : Nat.Prime 1777 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 37] (by decide +kernel) (by simp [p_2, p_3, p_37])

theorem p_1787 : Nat.Prime 1787 :=
  prime_of_cert _ 2 [2, 19, 47] (by decide +kernel) (by simp [p_2, p_19, p_47])

theorem p_1801 : Nat.Prime 1801 :=
  prime_of_cert _ 11 [2, 2, 2, 3, 3, 5, 5] (by decide +kernel) (by simp [p_2, p_3, p_5])

theorem p_1823 : Nat.Prime 1823 :=
  prime_of_cert _ 5 [2, 911] (by decide +kernel) (by simp [p_2, p_911])

theorem p_1847 : Nat.Prime 1847 :=
  prime_of_cert _ 5 [2, 13, 71] (by decide +kernel) (by simp [p_2, p_13, p_71])

theorem p_1867 : Nat.Prime 1867 :=
  prime_of_cert _ 2 [2, 3, 311] (by decide +kernel) (by simp [p_2, p_3, p_311])

theorem p_1879 : Nat.Prime 1879 :=
  prime_of_cert _ 6 [2, 3, 313] (by decide +kernel) (by simp [p_2, p_3, p_313])

theorem p_2003 : Nat.Prime 2003 :=
  prime_of_cert _ 5 [2, 7, 11, 13] (by decide +kernel) (by simp [p_2, p_7, p_11, p_13])

theorem p_2029 : Nat.Prime 2029 :=
  prime_of_cert _ 2 [2, 2, 3, 13, 13] (by decide +kernel) (by simp [p_2, p_3, p_13])

theorem p_2087 : Nat.Prime 2087 :=
  prime_of_cert _ 5 [2, 7, 149] (by decide +kernel) (by simp [p_2, p_7, p_149])

theorem p_2113 : Nat.Prime 2113 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide +kernel) (by simp [p_2, p_3, p_11])

theorem p_2129 : Nat.Prime 2129 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 7, 19] (by decide +kernel) (by simp [p_2, p_7, p_19])

theorem p_2137 : Nat.Prime 2137 :=
  prime_of_cert _ 10 [2, 2, 2, 3, 89] (by decide +kernel) (by simp [p_2, p_3, p_89])

theorem p_2203 : Nat.Prime 2203 :=
  prime_of_cert _ 5 [2, 3, 367] (by decide +kernel) (by simp [p_2, p_3, p_367])

theorem p_2207 : Nat.Prime 2207 :=
  prime_of_cert _ 5 [2, 1103] (by decide +kernel) (by simp [p_2, p_1103])

theorem p_2251 : Nat.Prime 2251 :=
  prime_of_cert _ 7 [2, 3, 3, 5, 5, 5] (by decide +kernel) (by simp [p_2, p_3, p_5])

theorem p_2269 : Nat.Prime 2269 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 3, 3, 7] (by decide +kernel) (by simp [p_2, p_3, p_7])

theorem p_2281 : Nat.Prime 2281 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 5, 19] (by decide +kernel) (by simp [p_2, p_3, p_5, p_19])

theorem p_2287 : Nat.Prime 2287 :=
  prime_of_cert _ 19 [2, 3, 3, 127] (by decide +kernel) (by simp [p_2, p_3, p_127])

theorem p_2293 : Nat.Prime 2293 :=
  prime_of_cert _ 2 [2, 2, 3, 191] (by decide +kernel) (by simp [p_2, p_3, p_191])

theorem p_2357 : Nat.Prime 2357 :=
  prime_of_cert _ 2 [2, 2, 19, 31] (by decide +kernel) (by simp [p_2, p_19, p_31])

theorem p_2389 : Nat.Prime 2389 :=
  prime_of_cert _ 2 [2, 2, 3, 199] (by decide +kernel) (by simp [p_2, p_3, p_199])

theorem p_2411 : Nat.Prime 2411 :=
  prime_of_cert _ 6 [2, 5, 241] (by decide +kernel) (by simp [p_2, p_5, p_241])

theorem p_2417 : Nat.Prime 2417 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 151] (by decide +kernel) (by simp [p_2, p_151])

theorem p_2423 : Nat.Prime 2423 :=
  prime_of_cert _ 5 [2, 7, 173] (by decide +kernel) (by simp [p_2, p_7, p_173])

theorem p_2521 : Nat.Prime 2521 :=
  prime_of_cert _ 17 [2, 2, 2, 3, 3, 5, 7] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7])

theorem p_2549 : Nat.Prime 2549 :=
  prime_of_cert _ 2 [2, 2, 7, 7, 13] (by decide +kernel) (by simp [p_2, p_7, p_13])

theorem p_2557 : Nat.Prime 2557 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 71] (by decide +kernel) (by simp [p_2, p_3, p_71])

theorem p_2591 : Nat.Prime 2591 :=
  prime_of_cert _ 7 [2, 5, 7, 37] (by decide +kernel) (by simp [p_2, p_5, p_7, p_37])

theorem p_2621 : Nat.Prime 2621 :=
  prime_of_cert _ 2 [2, 2, 5, 131] (by decide +kernel) (by simp [p_2, p_5, p_131])

theorem p_2647 : Nat.Prime 2647 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 7, 7] (by decide +kernel) (by simp [p_2, p_3, p_7])

theorem p_2687 : Nat.Prime 2687 :=
  prime_of_cert _ 5 [2, 17, 79] (by decide +kernel) (by simp [p_2, p_17, p_79])

theorem p_2693 : Nat.Prime 2693 :=
  prime_of_cert _ 2 [2, 2, 673] (by decide +kernel) (by simp [p_2, p_673])

theorem p_2719 : Nat.Prime 2719 :=
  prime_of_cert _ 3 [2, 3, 3, 151] (by decide +kernel) (by simp [p_2, p_3, p_151])

theorem p_2741 : Nat.Prime 2741 :=
  prime_of_cert _ 2 [2, 2, 5, 137] (by decide +kernel) (by simp [p_2, p_5, p_137])

theorem p_2777 : Nat.Prime 2777 :=
  prime_of_cert _ 3 [2, 2, 2, 347] (by decide +kernel) (by simp [p_2, p_347])

theorem p_2801 : Nat.Prime 2801 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 5, 5, 7] (by decide +kernel) (by simp [p_2, p_5, p_7])

theorem p_2803 : Nat.Prime 2803 :=
  prime_of_cert _ 2 [2, 3, 467] (by decide +kernel) (by simp [p_2, p_3, p_467])

theorem p_2843 : Nat.Prime 2843 :=
  prime_of_cert _ 2 [2, 7, 7, 29] (by decide +kernel) (by simp [p_2, p_7, p_29])

theorem p_2861 : Nat.Prime 2861 :=
  prime_of_cert _ 2 [2, 2, 5, 11, 13] (by decide +kernel) (by simp [p_2, p_5, p_11, p_13])

theorem p_2927 : Nat.Prime 2927 :=
  prime_of_cert _ 5 [2, 7, 11, 19] (by decide +kernel) (by simp [p_2, p_7, p_11, p_19])

theorem p_2971 : Nat.Prime 2971 :=
  prime_of_cert _ 10 [2, 3, 3, 3, 5, 11] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11])

theorem p_3001 : Nat.Prime 3001 :=
  prime_of_cert _ 14 [2, 2, 2, 3, 5, 5, 5] (by decide +kernel) (by simp [p_2, p_3, p_5])

theorem p_3011 : Nat.Prime 3011 :=
  prime_of_cert _ 2 [2, 5, 7, 43] (by decide +kernel) (by simp [p_2, p_5, p_7, p_43])

theorem p_3019 : Nat.Prime 3019 :=
  prime_of_cert _ 2 [2, 3, 503] (by decide +kernel) (by simp [p_2, p_3, p_503])

theorem p_3023 : Nat.Prime 3023 :=
  prime_of_cert _ 5 [2, 1511] (by decide +kernel) (by simp [p_2, p_1511])

theorem p_3037 : Nat.Prime 3037 :=
  prime_of_cert _ 2 [2, 2, 3, 11, 23] (by decide +kernel) (by simp [p_2, p_3, p_11, p_23])

theorem p_3089 : Nat.Prime 3089 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 193] (by decide +kernel) (by simp [p_2, p_193])

theorem p_3121 : Nat.Prime 3121 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 3, 5, 13] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13])

theorem p_3221 : Nat.Prime 3221 :=
  prime_of_cert _ 10 [2, 2, 5, 7, 23] (by decide +kernel) (by simp [p_2, p_5, p_7, p_23])

theorem p_3229 : Nat.Prime 3229 :=
  prime_of_cert _ 6 [2, 2, 3, 269] (by decide +kernel) (by simp [p_2, p_3, p_269])

theorem p_3253 : Nat.Prime 3253 :=
  prime_of_cert _ 2 [2, 2, 3, 271] (by decide +kernel) (by simp [p_2, p_3, p_271])

theorem p_3323 : Nat.Prime 3323 :=
  prime_of_cert _ 2 [2, 11, 151] (by decide +kernel) (by simp [p_2, p_11, p_151])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_3407 : Nat.Prime 3407 :=
  prime_of_cert _ 5 [2, 13, 131] (by decide +kernel) (by simp [p_2, p_13, p_131])

theorem p_3467 : Nat.Prime 3467 :=
  prime_of_cert _ 2 [2, 1733] (by decide +kernel) (by simp [p_2, p_1733])

theorem p_3491 : Nat.Prime 3491 :=
  prime_of_cert _ 2 [2, 5, 349] (by decide +kernel) (by simp [p_2, p_5, p_349])

theorem p_3539 : Nat.Prime 3539 :=
  prime_of_cert _ 2 [2, 29, 61] (by decide +kernel) (by simp [p_2, p_29, p_61])

theorem p_3593 : Nat.Prime 3593 :=
  prime_of_cert _ 3 [2, 2, 2, 449] (by decide +kernel) (by simp [p_2, p_449])

theorem p_3613 : Nat.Prime 3613 :=
  prime_of_cert _ 2 [2, 2, 3, 7, 43] (by decide +kernel) (by simp [p_2, p_3, p_7, p_43])

theorem p_3659 : Nat.Prime 3659 :=
  prime_of_cert _ 2 [2, 31, 59] (by decide +kernel) (by simp [p_2, p_31, p_59])

theorem p_3739 : Nat.Prime 3739 :=
  prime_of_cert _ 7 [2, 3, 7, 89] (by decide +kernel) (by simp [p_2, p_3, p_7, p_89])

theorem p_3917 : Nat.Prime 3917 :=
  prime_of_cert _ 2 [2, 2, 11, 89] (by decide +kernel) (by simp [p_2, p_11, p_89])

theorem p_3931 : Nat.Prime 3931 :=
  prime_of_cert _ 2 [2, 3, 5, 131] (by decide +kernel) (by simp [p_2, p_3, p_5, p_131])

theorem p_4007 : Nat.Prime 4007 :=
  prime_of_cert _ 5 [2, 2003] (by decide +kernel) (by simp [p_2, p_2003])

theorem p_4013 : Nat.Prime 4013 :=
  prime_of_cert _ 2 [2, 2, 17, 59] (by decide +kernel) (by simp [p_2, p_17, p_59])

theorem p_4057 : Nat.Prime 4057 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 13, 13] (by decide +kernel) (by simp [p_2, p_3, p_13])

theorem p_4157 : Nat.Prime 4157 :=
  prime_of_cert _ 2 [2, 2, 1039] (by decide +kernel) (by simp [p_2, p_1039])

theorem p_4231 : Nat.Prime 4231 :=
  prime_of_cert _ 3 [2, 3, 3, 5, 47] (by decide +kernel) (by simp [p_2, p_3, p_5, p_47])

theorem p_4241 : Nat.Prime 4241 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 5, 53] (by decide +kernel) (by simp [p_2, p_5, p_53])

theorem p_4259 : Nat.Prime 4259 :=
  prime_of_cert _ 2 [2, 2129] (by decide +kernel) (by simp [p_2, p_2129])

theorem p_4273 : Nat.Prime 4273 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 89] (by decide +kernel) (by simp [p_2, p_3, p_89])

theorem p_4493 : Nat.Prime 4493 :=
  prime_of_cert _ 2 [2, 2, 1123] (by decide +kernel) (by simp [p_2, p_1123])

theorem p_4517 : Nat.Prime 4517 :=
  prime_of_cert _ 2 [2, 2, 1129] (by decide +kernel) (by simp [p_2, p_1129])

theorem p_4759 : Nat.Prime 4759 :=
  prime_of_cert _ 3 [2, 3, 13, 61] (by decide +kernel) (by simp [p_2, p_3, p_13, p_61])

theorem p_4943 : Nat.Prime 4943 :=
  prime_of_cert _ 7 [2, 7, 353] (by decide +kernel) (by simp [p_2, p_7, p_353])

theorem p_5101 : Nat.Prime 5101 :=
  prime_of_cert _ 6 [2, 2, 3, 5, 5, 17] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17])

theorem p_5381 : Nat.Prime 5381 :=
  prime_of_cert _ 3 [2, 2, 5, 269] (by decide +kernel) (by simp [p_2, p_5, p_269])

theorem p_5387 : Nat.Prime 5387 :=
  prime_of_cert _ 2 [2, 2693] (by decide +kernel) (by simp [p_2, p_2693])

theorem p_5413 : Nat.Prime 5413 :=
  prime_of_cert _ 5 [2, 2, 3, 11, 41] (by decide +kernel) (by simp [p_2, p_3, p_11, p_41])

theorem p_5449 : Nat.Prime 5449 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 227] (by decide +kernel) (by simp [p_2, p_3, p_227])

theorem p_5527 : Nat.Prime 5527 :=
  prime_of_cert _ 5 [2, 3, 3, 307] (by decide +kernel) (by simp [p_2, p_3, p_307])

theorem p_5657 : Nat.Prime 5657 :=
  prime_of_cert _ 3 [2, 2, 2, 7, 101] (by decide +kernel) (by simp [p_2, p_7, p_101])

theorem p_5693 : Nat.Prime 5693 :=
  prime_of_cert _ 2 [2, 2, 1423] (by decide +kernel) (by simp [p_2, p_1423])

theorem p_5711 : Nat.Prime 5711 :=
  prime_of_cert _ 19 [2, 5, 571] (by decide +kernel) (by simp [p_2, p_5, p_571])

theorem p_5981 : Nat.Prime 5981 :=
  prime_of_cert _ 3 [2, 2, 5, 13, 23] (by decide +kernel) (by simp [p_2, p_5, p_13, p_23])

theorem p_5987 : Nat.Prime 5987 :=
  prime_of_cert _ 2 [2, 41, 73] (by decide +kernel) (by simp [p_2, p_41, p_73])

theorem p_6037 : Nat.Prime 6037 :=
  prime_of_cert _ 5 [2, 2, 3, 503] (by decide +kernel) (by simp [p_2, p_3, p_503])

theorem p_6113 : Nat.Prime 6113 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 191] (by decide +kernel) (by simp [p_2, p_191])

theorem p_6173 : Nat.Prime 6173 :=
  prime_of_cert _ 2 [2, 2, 1543] (by decide +kernel) (by simp [p_2, p_1543])

theorem p_6263 : Nat.Prime 6263 :=
  prime_of_cert _ 5 [2, 31, 101] (by decide +kernel) (by simp [p_2, p_31, p_101])

theorem p_6491 : Nat.Prime 6491 :=
  prime_of_cert _ 2 [2, 5, 11, 59] (by decide +kernel) (by simp [p_2, p_5, p_11, p_59])

theorem p_6607 : Nat.Prime 6607 :=
  prime_of_cert _ 3 [2, 3, 3, 367] (by decide +kernel) (by simp [p_2, p_3, p_367])

theorem p_6637 : Nat.Prime 6637 :=
  prime_of_cert _ 2 [2, 2, 3, 7, 79] (by decide +kernel) (by simp [p_2, p_3, p_7, p_79])

theorem p_6691 : Nat.Prime 6691 :=
  prime_of_cert _ 2 [2, 3, 5, 223] (by decide +kernel) (by simp [p_2, p_3, p_5, p_223])

theorem p_6733 : Nat.Prime 6733 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 11, 17] (by decide +kernel) (by simp [p_2, p_3, p_11, p_17])

theorem p_6911 : Nat.Prime 6911 :=
  prime_of_cert _ 7 [2, 5, 691] (by decide +kernel) (by simp [p_2, p_5, p_691])

theorem p_7019 : Nat.Prime 7019 :=
  prime_of_cert _ 2 [2, 11, 11, 29] (by decide +kernel) (by simp [p_2, p_11, p_29])

theorem p_7079 : Nat.Prime 7079 :=
  prime_of_cert _ 7 [2, 3539] (by decide +kernel) (by simp [p_2, p_3539])

theorem p_7109 : Nat.Prime 7109 :=
  prime_of_cert _ 2 [2, 2, 1777] (by decide +kernel) (by simp [p_2, p_1777])

theorem p_7187 : Nat.Prime 7187 :=
  prime_of_cert _ 2 [2, 3593] (by decide +kernel) (by simp [p_2, p_3593])

theorem p_7321 : Nat.Prime 7321 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 5, 61] (by decide +kernel) (by simp [p_2, p_3, p_5, p_61])

theorem p_7333 : Nat.Prime 7333 :=
  prime_of_cert _ 6 [2, 2, 3, 13, 47] (by decide +kernel) (by simp [p_2, p_3, p_13, p_47])

theorem p_7573 : Nat.Prime 7573 :=
  prime_of_cert _ 2 [2, 2, 3, 631] (by decide +kernel) (by simp [p_2, p_3, p_631])

theorem p_7583 : Nat.Prime 7583 :=
  prime_of_cert _ 5 [2, 17, 223] (by decide +kernel) (by simp [p_2, p_17, p_223])

theorem p_7883 : Nat.Prime 7883 :=
  prime_of_cert _ 2 [2, 7, 563] (by decide +kernel) (by simp [p_2, p_7, p_563])

theorem p_7933 : Nat.Prime 7933 :=
  prime_of_cert _ 2 [2, 2, 3, 661] (by decide +kernel) (by simp [p_2, p_3, p_661])

theorem p_8167 : Nat.Prime 8167 :=
  prime_of_cert _ 3 [2, 3, 1361] (by decide +kernel) (by simp [p_2, p_3, p_1361])

theorem p_8231 : Nat.Prime 8231 :=
  prime_of_cert _ 11 [2, 5, 823] (by decide +kernel) (by simp [p_2, p_5, p_823])

theorem p_8461 : Nat.Prime 8461 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 5, 47] (by decide +kernel) (by simp [p_2, p_3, p_5, p_47])

theorem p_8467 : Nat.Prime 8467 :=
  prime_of_cert _ 2 [2, 3, 17, 83] (by decide +kernel) (by simp [p_2, p_3, p_17, p_83])

theorem p_9173 : Nat.Prime 9173 :=
  prime_of_cert _ 2 [2, 2, 2293] (by decide +kernel) (by simp [p_2, p_2293])

theorem p_9377 : Nat.Prime 9377 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 293] (by decide +kernel) (by simp [p_2, p_293])

theorem p_9491 : Nat.Prime 9491 :=
  prime_of_cert _ 2 [2, 5, 13, 73] (by decide +kernel) (by simp [p_2, p_5, p_13, p_73])

theorem p_9629 : Nat.Prime 9629 :=
  prime_of_cert _ 2 [2, 2, 29, 83] (by decide +kernel) (by simp [p_2, p_29, p_83])

theorem p_9677 : Nat.Prime 9677 :=
  prime_of_cert _ 2 [2, 2, 41, 59] (by decide +kernel) (by simp [p_2, p_41, p_59])

theorem p_9679 : Nat.Prime 9679 :=
  prime_of_cert _ 3 [2, 3, 1613] (by decide +kernel) (by simp [p_2, p_3, p_1613])

theorem p_9887 : Nat.Prime 9887 :=
  prime_of_cert _ 5 [2, 4943] (by decide +kernel) (by simp [p_2, p_4943])

theorem p_9901 : Nat.Prime 9901 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 5, 5, 11] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11])

theorem p_10093 : Nat.Prime 10093 :=
  prime_of_cert _ 2 [2, 2, 3, 29, 29] (by decide +kernel) (by simp [p_2, p_3, p_29])

theorem p_11149 : Nat.Prime 11149 :=
  prime_of_cert _ 10 [2, 2, 3, 929] (by decide +kernel) (by simp [p_2, p_3, p_929])

theorem p_11171 : Nat.Prime 11171 :=
  prime_of_cert _ 2 [2, 5, 1117] (by decide +kernel) (by simp [p_2, p_5, p_1117])

theorem p_11311 : Nat.Prime 11311 :=
  prime_of_cert _ 3 [2, 3, 5, 13, 29] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_29])

theorem p_11423 : Nat.Prime 11423 :=
  prime_of_cert _ 5 [2, 5711] (by decide +kernel) (by simp [p_2, p_5711])

theorem p_11447 : Nat.Prime 11447 :=
  prime_of_cert _ 5 [2, 59, 97] (by decide +kernel) (by simp [p_2, p_59, p_97])

theorem p_11503 : Nat.Prime 11503 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 3, 71] (by decide +kernel) (by simp [p_2, p_3, p_71])

theorem p_11681 : Nat.Prime 11681 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 73] (by decide +kernel) (by simp [p_2, p_5, p_73])

theorem p_11863 : Nat.Prime 11863 :=
  prime_of_cert _ 3 [2, 3, 3, 659] (by decide +kernel) (by simp [p_2, p_3, p_659])

theorem p_11867 : Nat.Prime 11867 :=
  prime_of_cert _ 2 [2, 17, 349] (by decide +kernel) (by simp [p_2, p_17, p_349])

theorem p_12041 : Nat.Prime 12041 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 7, 43] (by decide +kernel) (by simp [p_2, p_5, p_7, p_43])

theorem p_12161 : Nat.Prime 12161 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 19] (by decide +kernel) (by simp [p_2, p_5, p_19])

theorem p_12641 : Nat.Prime 12641 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel) (by simp [p_2, p_5, p_79])

theorem p_12703 : Nat.Prime 12703 :=
  prime_of_cert _ 3 [2, 3, 29, 73] (by decide +kernel) (by simp [p_2, p_3, p_29, p_73])

theorem p_13457 : Nat.Prime 13457 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 29, 29] (by decide +kernel) (by simp [p_2, p_29])

theorem p_13723 : Nat.Prime 13723 :=
  prime_of_cert _ 2 [2, 3, 2287] (by decide +kernel) (by simp [p_2, p_3, p_2287])

theorem p_14051 : Nat.Prime 14051 :=
  prime_of_cert _ 2 [2, 5, 5, 281] (by decide +kernel) (by simp [p_2, p_5, p_281])

theorem p_14159 : Nat.Prime 14159 :=
  prime_of_cert _ 13 [2, 7079] (by decide +kernel) (by simp [p_2, p_7079])

theorem p_14503 : Nat.Prime 14503 :=
  prime_of_cert _ 3 [2, 3, 2417] (by decide +kernel) (by simp [p_2, p_3, p_2417])

theorem p_14929 : Nat.Prime 14929 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 3, 311] (by decide +kernel) (by simp [p_2, p_3, p_311])

theorem p_15031 : Nat.Prime 15031 :=
  prime_of_cert _ 3 [2, 3, 3, 5, 167] (by decide +kernel) (by simp [p_2, p_3, p_5, p_167])

theorem p_15217 : Nat.Prime 15217 :=
  prime_of_cert _ 10 [2, 2, 2, 2, 3, 317] (by decide +kernel) (by simp [p_2, p_3, p_317])

theorem p_15263 : Nat.Prime 15263 :=
  prime_of_cert _ 5 [2, 13, 587] (by decide +kernel) (by simp [p_2, p_13, p_587])

theorem p_15991 : Nat.Prime 15991 :=
  prime_of_cert _ 12 [2, 3, 5, 13, 41] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_41])

theorem p_16001 : Nat.Prime 16001 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel) (by simp [p_2, p_5])

theorem p_16091 : Nat.Prime 16091 :=
  prime_of_cert _ 6 [2, 5, 1609] (by decide +kernel) (by simp [p_2, p_5, p_1609])

theorem p_16411 : Nat.Prime 16411 :=
  prime_of_cert _ 3 [2, 3, 5, 547] (by decide +kernel) (by simp [p_2, p_3, p_5, p_547])

theorem p_16763 : Nat.Prime 16763 :=
  prime_of_cert _ 2 [2, 17, 17, 29] (by decide +kernel) (by simp [p_2, p_17, p_29])

theorem p_17167 : Nat.Prime 17167 :=
  prime_of_cert _ 3 [2, 3, 2861] (by decide +kernel) (by simp [p_2, p_3, p_2861])

theorem p_17183 : Nat.Prime 17183 :=
  prime_of_cert _ 5 [2, 11, 11, 71] (by decide +kernel) (by simp [p_2, p_11, p_71])

theorem p_17299 : Nat.Prime 17299 :=
  prime_of_cert _ 2 [2, 3, 3, 31, 31] (by decide +kernel) (by simp [p_2, p_3, p_31])

theorem p_17977 : Nat.Prime 17977 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 7, 107] (by decide +kernel) (by simp [p_2, p_3, p_7, p_107])

theorem p_17987 : Nat.Prime 17987 :=
  prime_of_cert _ 5 [2, 17, 23, 23] (by decide +kernel) (by simp [p_2, p_17, p_23])

theorem p_18593 : Nat.Prime 18593 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 7, 83] (by decide +kernel) (by simp [p_2, p_7, p_83])

theorem p_18973 : Nat.Prime 18973 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 17, 31] (by decide +kernel) (by simp [p_2, p_3, p_17, p_31])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_19181 : Nat.Prime 19181 :=
  prime_of_cert _ 2 [2, 2, 5, 7, 137] (by decide +kernel) (by simp [p_2, p_5, p_7, p_137])

theorem p_20233 : Nat.Prime 20233 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 281] (by decide +kernel) (by simp [p_2, p_3, p_281])

theorem p_20411 : Nat.Prime 20411 :=
  prime_of_cert _ 6 [2, 5, 13, 157] (by decide +kernel) (by simp [p_2, p_5, p_13, p_157])

theorem p_20887 : Nat.Prime 20887 :=
  prime_of_cert _ 3 [2, 3, 59, 59] (by decide +kernel) (by simp [p_2, p_3, p_59])

theorem p_21013 : Nat.Prime 21013 :=
  prime_of_cert _ 2 [2, 2, 3, 17, 103] (by decide +kernel) (by simp [p_2, p_3, p_17, p_103])

theorem p_22343 : Nat.Prime 22343 :=
  prime_of_cert _ 5 [2, 11171] (by decide +kernel) (by simp [p_2, p_11171])

theorem p_23431 : Nat.Prime 23431 :=
  prime_of_cert _ 3 [2, 3, 5, 11, 71] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11, p_71])

theorem p_23497 : Nat.Prime 23497 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 11, 89] (by decide +kernel) (by simp [p_2, p_3, p_11, p_89])

theorem p_23669 : Nat.Prime 23669 :=
  prime_of_cert _ 2 [2, 2, 61, 97] (by decide +kernel) (by simp [p_2, p_61, p_97])

theorem p_24979 : Nat.Prime 24979 :=
  prime_of_cert _ 2 [2, 3, 23, 181] (by decide +kernel) (by simp [p_2, p_3, p_23, p_181])

theorem p_25453 : Nat.Prime 25453 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 7, 101] (by decide +kernel) (by simp [p_2, p_3, p_7, p_101])

theorem p_26113 : Nat.Prime 26113 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel) (by simp [p_2, p_3, p_17])

theorem p_26437 : Nat.Prime 26437 :=
  prime_of_cert _ 5 [2, 2, 3, 2203] (by decide +kernel) (by simp [p_2, p_3, p_2203])

theorem p_26731 : Nat.Prime 26731 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11])

theorem p_26959 : Nat.Prime 26959 :=
  prime_of_cert _ 6 [2, 3, 4493] (by decide +kernel) (by simp [p_2, p_3, p_4493])

theorem p_26987 : Nat.Prime 26987 :=
  prime_of_cert _ 2 [2, 103, 131] (by decide +kernel) (by simp [p_2, p_103, p_131])

theorem p_27551 : Nat.Prime 27551 :=
  prime_of_cert _ 17 [2, 5, 5, 19, 29] (by decide +kernel) (by simp [p_2, p_5, p_19, p_29])

theorem p_27799 : Nat.Prime 27799 :=
  prime_of_cert _ 7 [2, 3, 41, 113] (by decide +kernel) (by simp [p_2, p_3, p_41, p_113])

theorem p_28319 : Nat.Prime 28319 :=
  prime_of_cert _ 7 [2, 14159] (by decide +kernel) (by simp [p_2, p_14159])

theorem p_28541 : Nat.Prime 28541 :=
  prime_of_cert _ 2 [2, 2, 5, 1427] (by decide +kernel) (by simp [p_2, p_5, p_1427])

theorem p_28859 : Nat.Prime 28859 :=
  prime_of_cert _ 2 [2, 47, 307] (by decide +kernel) (by simp [p_2, p_47, p_307])

theorem p_29077 : Nat.Prime 29077 :=
  prime_of_cert _ 2 [2, 2, 3, 2423] (by decide +kernel) (by simp [p_2, p_3, p_2423])

theorem p_29179 : Nat.Prime 29179 :=
  prime_of_cert _ 13 [2, 3, 3, 1621] (by decide +kernel) (by simp [p_2, p_3, p_1621])

theorem p_29333 : Nat.Prime 29333 :=
  prime_of_cert _ 2 [2, 2, 7333] (by decide +kernel) (by simp [p_2, p_7333])

theorem p_29423 : Nat.Prime 29423 :=
  prime_of_cert _ 5 [2, 47, 313] (by decide +kernel) (by simp [p_2, p_47, p_313])

theorem p_30389 : Nat.Prime 30389 :=
  prime_of_cert _ 2 [2, 2, 71, 107] (by decide +kernel) (by simp [p_2, p_71, p_107])

theorem p_31477 : Nat.Prime 31477 :=
  prime_of_cert _ 6 [2, 2, 3, 43, 61] (by decide +kernel) (by simp [p_2, p_3, p_43, p_61])

theorem p_31849 : Nat.Prime 31849 :=
  prime_of_cert _ 14 [2, 2, 2, 3, 1327] (by decide +kernel) (by simp [p_2, p_3, p_1327])

theorem p_32573 : Nat.Prime 32573 :=
  prime_of_cert _ 2 [2, 2, 17, 479] (by decide +kernel) (by simp [p_2, p_17, p_479])

theorem p_34499 : Nat.Prime 34499 :=
  prime_of_cert _ 2 [2, 47, 367] (by decide +kernel) (by simp [p_2, p_47, p_367])

theorem p_37253 : Nat.Prime 37253 :=
  prime_of_cert _ 2 [2, 2, 67, 139] (by decide +kernel) (by simp [p_2, p_67, p_139])

theorem p_37861 : Nat.Prime 37861 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 631] (by decide +kernel) (by simp [p_2, p_3, p_5, p_631])

theorem p_38873 : Nat.Prime 38873 :=
  prime_of_cert _ 3 [2, 2, 2, 43, 113] (by decide +kernel) (by simp [p_2, p_43, p_113])

theorem p_38917 : Nat.Prime 38917 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 23, 47] (by decide +kernel) (by simp [p_2, p_3, p_23, p_47])

theorem p_39239 : Nat.Prime 39239 :=
  prime_of_cert _ 7 [2, 23, 853] (by decide +kernel) (by simp [p_2, p_23, p_853])

theorem p_39367 : Nat.Prime 39367 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3] (by decide +kernel) (by simp [p_2, p_3])

theorem p_39509 : Nat.Prime 39509 :=
  prime_of_cert _ 3 [2, 2, 7, 17, 83] (by decide +kernel) (by simp [p_2, p_7, p_17, p_83])

theorem p_40357 : Nat.Prime 40357 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 19, 59] (by decide +kernel) (by simp [p_2, p_3, p_19, p_59])

theorem p_40771 : Nat.Prime 40771 :=
  prime_of_cert _ 10 [2, 3, 3, 3, 5, 151] (by decide +kernel) (by simp [p_2, p_3, p_5, p_151])

theorem p_40993 : Nat.Prime 40993 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 7, 61] (by decide +kernel) (by simp [p_2, p_3, p_7, p_61])

theorem p_42013 : Nat.Prime 42013 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 3, 389] (by decide +kernel) (by simp [p_2, p_3, p_389])

theorem p_43291 : Nat.Prime 43291 :=
  prime_of_cert _ 3 [2, 3, 3, 5, 13, 37] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_37])

theorem p_44647 : Nat.Prime 44647 :=
  prime_of_cert _ 5 [2, 3, 7, 1063] (by decide +kernel) (by simp [p_2, p_3, p_7, p_1063])

theorem p_45013 : Nat.Prime 45013 :=
  prime_of_cert _ 2 [2, 2, 3, 11, 11, 31] (by decide +kernel) (by simp [p_2, p_3, p_11, p_31])

theorem p_45319 : Nat.Prime 45319 :=
  prime_of_cert _ 3 [2, 3, 7, 13, 83] (by decide +kernel) (by simp [p_2, p_3, p_7, p_13, p_83])

theorem p_45757 : Nat.Prime 45757 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 31, 41] (by decide +kernel) (by simp [p_2, p_3, p_31, p_41])

theorem p_46817 : Nat.Prime 46817 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 7, 11, 19] (by decide +kernel) (by simp [p_2, p_7, p_11, p_19])

theorem p_47381 : Nat.Prime 47381 :=
  prime_of_cert _ 2 [2, 2, 5, 23, 103] (by decide +kernel) (by simp [p_2, p_5, p_23, p_103])

theorem p_51061 : Nat.Prime 51061 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 23, 37] (by decide +kernel) (by simp [p_2, p_3, p_5, p_23, p_37])

theorem p_52291 : Nat.Prime 52291 :=
  prime_of_cert _ 7 [2, 3, 3, 5, 7, 83] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_83])

theorem p_56263 : Nat.Prime 56263 :=
  prime_of_cert _ 3 [2, 3, 9377] (by decide +kernel) (by simp [p_2, p_3, p_9377])

theorem p_56857 : Nat.Prime 56857 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 23, 103] (by decide +kernel) (by simp [p_2, p_3, p_23, p_103])

theorem p_58129 : Nat.Prime 58129 :=
  prime_of_cert _ 13 [2, 2, 2, 2, 3, 7, 173] (by decide +kernel) (by simp [p_2, p_3, p_7, p_173])

theorem p_58889 : Nat.Prime 58889 :=
  prime_of_cert _ 3 [2, 2, 2, 17, 433] (by decide +kernel) (by simp [p_2, p_17, p_433])

theorem p_59369 : Nat.Prime 59369 :=
  prime_of_cert _ 3 [2, 2, 2, 41, 181] (by decide +kernel) (by simp [p_2, p_41, p_181])

theorem p_59617 : Nat.Prime 59617 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 23] (by decide +kernel) (by simp [p_2, p_3, p_23])

theorem p_62627 : Nat.Prime 62627 :=
  prime_of_cert _ 2 [2, 173, 181] (by decide +kernel) (by simp [p_2, p_173, p_181])

theorem p_65147 : Nat.Prime 65147 :=
  prime_of_cert _ 2 [2, 32573] (by decide +kernel) (by simp [p_2, p_32573])

theorem p_67289 : Nat.Prime 67289 :=
  prime_of_cert _ 3 [2, 2, 2, 13, 647] (by decide +kernel) (by simp [p_2, p_13, p_647])

theorem p_67493 : Nat.Prime 67493 :=
  prime_of_cert _ 2 [2, 2, 47, 359] (by decide +kernel) (by simp [p_2, p_47, p_359])

theorem p_68683 : Nat.Prime 68683 :=
  prime_of_cert _ 2 [2, 3, 11447] (by decide +kernel) (by simp [p_2, p_3, p_11447])

theorem p_71527 : Nat.Prime 71527 :=
  prime_of_cert _ 3 [2, 3, 7, 13, 131] (by decide +kernel) (by simp [p_2, p_3, p_7, p_13, p_131])

theorem p_71843 : Nat.Prime 71843 :=
  prime_of_cert _ 2 [2, 17, 2113] (by decide +kernel) (by simp [p_2, p_17, p_2113])

theorem p_72227 : Nat.Prime 72227 :=
  prime_of_cert _ 2 [2, 7, 7, 11, 67] (by decide +kernel) (by simp [p_2, p_7, p_11, p_67])

theorem p_72673 : Nat.Prime 72673 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 757] (by decide +kernel) (by simp [p_2, p_3, p_757])

theorem p_77417 : Nat.Prime 77417 :=
  prime_of_cert _ 3 [2, 2, 2, 9677] (by decide +kernel) (by simp [p_2, p_9677])

theorem p_78139 : Nat.Prime 78139 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 1447] (by decide +kernel) (by simp [p_2, p_3, p_1447])

theorem p_79423 : Nat.Prime 79423 :=
  prime_of_cert _ 3 [2, 3, 7, 31, 61] (by decide +kernel) (by simp [p_2, p_3, p_7, p_31, p_61])

theorem p_80231 : Nat.Prime 80231 :=
  prime_of_cert _ 7 [2, 5, 71, 113] (by decide +kernel) (by simp [p_2, p_5, p_71, p_113])

theorem p_81071 : Nat.Prime 81071 :=
  prime_of_cert _ 7 [2, 5, 11, 11, 67] (by decide +kernel) (by simp [p_2, p_5, p_11, p_67])

theorem p_83399 : Nat.Prime 83399 :=
  prime_of_cert _ 7 [2, 7, 7, 23, 37] (by decide +kernel) (by simp [p_2, p_7, p_23, p_37])

theorem p_87151 : Nat.Prime 87151 :=
  prime_of_cert _ 3 [2, 3, 5, 5, 7, 83] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_83])

theorem p_90031 : Nat.Prime 90031 :=
  prime_of_cert _ 3 [2, 3, 5, 3001] (by decide +kernel) (by simp [p_2, p_3, p_5, p_3001])

theorem p_92671 : Nat.Prime 92671 :=
  prime_of_cert _ 3 [2, 3, 5, 3089] (by decide +kernel) (by simp [p_2, p_3, p_5, p_3089])

theorem p_92761 : Nat.Prime 92761 :=
  prime_of_cert _ 26 [2, 2, 2, 3, 5, 773] (by decide +kernel) (by simp [p_2, p_3, p_5, p_773])

theorem p_95773 : Nat.Prime 95773 :=
  prime_of_cert _ 7 [2, 2, 3, 23, 347] (by decide +kernel) (by simp [p_2, p_3, p_23, p_347])

theorem p_96329 : Nat.Prime 96329 :=
  prime_of_cert _ 3 [2, 2, 2, 12041] (by decide +kernel) (by simp [p_2, p_12041])

theorem p_97961 : Nat.Prime 97961 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 31, 79] (by decide +kernel) (by simp [p_2, p_5, p_31, p_79])

theorem p_101797 : Nat.Prime 101797 :=
  prime_of_cert _ 2 [2, 2, 3, 17, 499] (by decide +kernel) (by simp [p_2, p_3, p_17, p_499])

theorem p_102983 : Nat.Prime 102983 :=
  prime_of_cert _ 5 [2, 11, 31, 151] (by decide +kernel) (by simp [p_2, p_11, p_31, p_151])

theorem p_103099 : Nat.Prime 103099 :=
  prime_of_cert _ 10 [2, 3, 17183] (by decide +kernel) (by simp [p_2, p_3, p_17183])

theorem p_103681 : Nat.Prime 103681 :=
  prime_of_cert _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel) (by simp [p_2, p_3, p_5])

theorem p_107171 : Nat.Prime 107171 :=
  prime_of_cert _ 10 [2, 5, 7, 1531] (by decide +kernel) (by simp [p_2, p_5, p_7, p_1531])

theorem p_107837 : Nat.Prime 107837 :=
  prime_of_cert _ 2 [2, 2, 26959] (by decide +kernel) (by simp [p_2, p_26959])

theorem p_111973 : Nat.Prime 111973 :=
  prime_of_cert _ 2 [2, 2, 3, 7, 31, 43] (by decide +kernel) (by simp [p_2, p_3, p_7, p_31, p_43])

theorem p_114679 : Nat.Prime 114679 :=
  prime_of_cert _ 6 [2, 3, 3, 23, 277] (by decide +kernel) (by simp [p_2, p_3, p_23, p_277])

theorem p_115123 : Nat.Prime 115123 :=
  prime_of_cert _ 5 [2, 3, 7, 2741] (by decide +kernel) (by simp [p_2, p_3, p_7, p_2741])

theorem p_117643 : Nat.Prime 117643 :=
  prime_of_cert _ 2 [2, 3, 7, 2801] (by decide +kernel) (by simp [p_2, p_3, p_7, p_2801])

theorem p_119087 : Nat.Prime 119087 :=
  prime_of_cert _ 5 [2, 11, 5413] (by decide +kernel) (by simp [p_2, p_11, p_5413])

theorem p_121403 : Nat.Prime 121403 :=
  prime_of_cert _ 2 [2, 101, 601] (by decide +kernel) (by simp [p_2, p_101, p_601])

theorem p_137077 : Nat.Prime 137077 :=
  prime_of_cert _ 2 [2, 2, 3, 11423] (by decide +kernel) (by simp [p_2, p_3, p_11423])

theorem p_140587 : Nat.Prime 140587 :=
  prime_of_cert _ 2 [2, 3, 23431] (by decide +kernel) (by simp [p_2, p_3, p_23431])

theorem p_151049 : Nat.Prime 151049 :=
  prime_of_cert _ 3 [2, 2, 2, 79, 239] (by decide +kernel) (by simp [p_2, p_79, p_239])

theorem p_151549 : Nat.Prime 151549 :=
  prime_of_cert _ 2 [2, 2, 3, 73, 173] (by decide +kernel) (by simp [p_2, p_3, p_73, p_173])

theorem p_161999 : Nat.Prime 161999 :=
  prime_of_cert _ 13 [2, 107, 757] (by decide +kernel) (by simp [p_2, p_107, p_757])

theorem p_162143 : Nat.Prime 162143 :=
  prime_of_cert _ 5 [2, 81071] (by decide +kernel) (by simp [p_2, p_81071])

theorem p_175463 : Nat.Prime 175463 :=
  prime_of_cert _ 5 [2, 7, 83, 151] (by decide +kernel) (by simp [p_2, p_7, p_83, p_151])

theorem p_183461 : Nat.Prime 183461 :=
  prime_of_cert _ 7 [2, 2, 5, 9173] (by decide +kernel) (by simp [p_2, p_5, p_9173])

theorem p_185267 : Nat.Prime 185267 :=
  prime_of_cert _ 2 [2, 17, 5449] (by decide +kernel) (by simp [p_2, p_17, p_5449])

theorem p_189817 : Nat.Prime 189817 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 11, 719] (by decide +kernel) (by simp [p_2, p_3, p_11, p_719])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_213281 : Nat.Prime 213281 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 31, 43] (by decide +kernel) (by simp [p_2, p_5, p_31, p_43])

theorem p_214507 : Nat.Prime 214507 :=
  prime_of_cert _ 3 [2, 3, 3, 17, 701] (by decide +kernel) (by simp [p_2, p_3, p_17, p_701])

theorem p_234211 : Nat.Prime 234211 :=
  prime_of_cert _ 2 [2, 3, 5, 37, 211] (by decide +kernel) (by simp [p_2, p_3, p_5, p_37, p_211])

theorem p_244711 : Nat.Prime 244711 :=
  prime_of_cert _ 6 [2, 3, 3, 5, 2719] (by decide +kernel) (by simp [p_2, p_3, p_5, p_2719])

theorem p_252761 : Nat.Prime 252761 :=
  prime_of_cert _ 6 [2, 2, 2, 5, 71, 89] (by decide +kernel) (by simp [p_2, p_5, p_71, p_89])

theorem p_257953 : Nat.Prime 257953 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 3, 2687] (by decide +kernel) (by simp [p_2, p_3, p_2687])

theorem p_278237 : Nat.Prime 278237 :=
  prime_of_cert _ 2 [2, 2, 7, 19, 523] (by decide +kernel) (by simp [p_2, p_7, p_19, p_523])

theorem p_278609 : Nat.Prime 278609 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 11, 1583] (by decide +kernel) (by simp [p_2, p_11, p_1583])

theorem p_291791 : Nat.Prime 291791 :=
  prime_of_cert _ 11 [2, 5, 29179] (by decide +kernel) (by simp [p_2, p_5, p_29179])

theorem p_304597 : Nat.Prime 304597 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 8461] (by decide +kernel) (by simp [p_2, p_3, p_8461])

theorem p_305471 : Nat.Prime 305471 :=
  prime_of_cert _ 11 [2, 5, 11, 2777] (by decide +kernel) (by simp [p_2, p_5, p_11, p_2777])

theorem p_305479 : Nat.Prime 305479 :=
  prime_of_cert _ 6 [2, 3, 3, 3, 5657] (by decide +kernel) (by simp [p_2, p_3, p_5657])

theorem p_318127 : Nat.Prime 318127 :=
  prime_of_cert _ 3 [2, 3, 37, 1433] (by decide +kernel) (by simp [p_2, p_3, p_37, p_1433])

theorem p_328897 : Nat.Prime 328897 :=
  prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 3, 3, 571] (by decide +kernel) (by simp [p_2, p_3, p_571])

theorem p_334777 : Nat.Prime 334777 :=
  prime_of_cert _ 35 [2, 2, 2, 3, 13, 29, 37] (by decide +kernel) (by simp [p_2, p_3, p_13, p_29, p_37])

theorem p_335261 : Nat.Prime 335261 :=
  prime_of_cert _ 2 [2, 2, 5, 16763] (by decide +kernel) (by simp [p_2, p_5, p_16763])

theorem p_364669 : Nat.Prime 364669 :=
  prime_of_cert _ 2 [2, 2, 3, 30389] (by decide +kernel) (by simp [p_2, p_3, p_30389])

theorem p_366923 : Nat.Prime 366923 :=
  prime_of_cert _ 2 [2, 183461] (by decide +kernel) (by simp [p_2, p_183461])

theorem p_389171 : Nat.Prime 389171 :=
  prime_of_cert _ 2 [2, 5, 38917] (by decide +kernel) (by simp [p_2, p_5, p_38917])

theorem p_390883 : Nat.Prime 390883 :=
  prime_of_cert _ 2 [2, 3, 65147] (by decide +kernel) (by simp [p_2, p_3, p_65147])

theorem p_392321 : Nat.Prime 392321 :=
  prime_of_cert _ 6 [2, 2, 2, 2, 2, 2, 2, 5, 613] (by decide +kernel) (by simp [p_2, p_5, p_613])

theorem p_393671 : Nat.Prime 393671 :=
  prime_of_cert _ 11 [2, 5, 39367] (by decide +kernel) (by simp [p_2, p_5, p_39367])

theorem p_402053 : Nat.Prime 402053 :=
  prime_of_cert _ 2 [2, 2, 7, 83, 173] (by decide +kernel) (by simp [p_2, p_7, p_83, p_173])

theorem p_403391 : Nat.Prime 403391 :=
  prime_of_cert _ 7 [2, 5, 13, 29, 107] (by decide +kernel) (by simp [p_2, p_5, p_13, p_29, p_107])

theorem p_404959 : Nat.Prime 404959 :=
  prime_of_cert _ 3 [2, 3, 67493] (by decide +kernel) (by simp [p_2, p_3, p_67493])

theorem p_412397 : Nat.Prime 412397 :=
  prime_of_cert _ 2 [2, 2, 103099] (by decide +kernel) (by simp [p_2, p_103099])

theorem p_418027 : Nat.Prime 418027 :=
  prime_of_cert _ 2 [2, 3, 7, 37, 269] (by decide +kernel) (by simp [p_2, p_3, p_7, p_37, p_269])

theorem p_422911 : Nat.Prime 422911 :=
  prime_of_cert _ 3 [2, 3, 3, 5, 37, 127] (by decide +kernel) (by simp [p_2, p_3, p_5, p_37, p_127])

theorem p_459509 : Nat.Prime 459509 :=
  prime_of_cert _ 2 [2, 2, 7, 16411] (by decide +kernel) (by simp [p_2, p_7, p_16411])

theorem p_467699 : Nat.Prime 467699 :=
  prime_of_cert _ 2 [2, 7, 11, 3037] (by decide +kernel) (by simp [p_2, p_7, p_11, p_3037])

theorem p_473173 : Nat.Prime 473173 :=
  prime_of_cert _ 5 [2, 2, 3, 7, 43, 131] (by decide +kernel) (by simp [p_2, p_3, p_7, p_43, p_131])

theorem p_476477 : Nat.Prime 476477 :=
  prime_of_cert _ 2 [2, 2, 7, 7, 11, 13, 17] (by decide +kernel) (by simp [p_2, p_7, p_11, p_13, p_17])

theorem p_487783 : Nat.Prime 487783 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 3, 3011] (by decide +kernel) (by simp [p_2, p_3, p_3011])

theorem p_540157 : Nat.Prime 540157 :=
  prime_of_cert _ 6 [2, 2, 3, 45013] (by decide +kernel) (by simp [p_2, p_3, p_45013])

theorem p_548309 : Nat.Prime 548309 :=
  prime_of_cert _ 2 [2, 2, 137077] (by decide +kernel) (by simp [p_2, p_137077])

theorem p_560939 : Nat.Prime 560939 :=
  prime_of_cert _ 2 [2, 7, 103, 389] (by decide +kernel) (by simp [p_2, p_7, p_103, p_389])

theorem p_562349 : Nat.Prime 562349 :=
  prime_of_cert _ 2 [2, 2, 140587] (by decide +kernel) (by simp [p_2, p_140587])

theorem p_600091 : Nat.Prime 600091 :=
  prime_of_cert _ 2 [2, 3, 5, 83, 241] (by decide +kernel) (by simp [p_2, p_3, p_5, p_83, p_241])

theorem p_644201 : Nat.Prime 644201 :=
  prime_of_cert _ 7 [2, 2, 2, 5, 5, 3221] (by decide +kernel) (by simp [p_2, p_5, p_3221])

theorem p_645083 : Nat.Prime 645083 :=
  prime_of_cert _ 2 [2, 17, 18973] (by decide +kernel) (by simp [p_2, p_17, p_18973])

theorem p_650567 : Nat.Prime 650567 :=
  prime_of_cert _ 5 [2, 7, 31, 1499] (by decide +kernel) (by simp [p_2, p_7, p_31, p_1499])

theorem p_683957 : Nat.Prime 683957 :=
  prime_of_cert _ 5 [2, 2, 7, 13, 1879] (by decide +kernel) (by simp [p_2, p_7, p_13, p_1879])

theorem p_696403 : Nat.Prime 696403 :=
  prime_of_cert _ 3 [2, 3, 3, 7, 5527] (by decide +kernel) (by simp [p_2, p_3, p_7, p_5527])

theorem p_696889 : Nat.Prime 696889 :=
  prime_of_cert _ 11 [2, 2, 2, 3, 3, 9679] (by decide +kernel) (by simp [p_2, p_3, p_9679])

theorem p_702983 : Nat.Prime 702983 :=
  prime_of_cert _ 5 [2, 7, 149, 337] (by decide +kernel) (by simp [p_2, p_7, p_149, p_337])

theorem p_715823 : Nat.Prime 715823 :=
  prime_of_cert _ 5 [2, 71, 71, 71] (by decide +kernel) (by simp [p_2, p_71])

theorem p_733847 : Nat.Prime 733847 :=
  prime_of_cert _ 5 [2, 366923] (by decide +kernel) (by simp [p_2, p_366923])

theorem p_740237 : Nat.Prime 740237 :=
  prime_of_cert _ 3 [2, 2, 7, 26437] (by decide +kernel) (by simp [p_2, p_7, p_26437])

theorem p_778523 : Nat.Prime 778523 :=
  prime_of_cert _ 2 [2, 97, 4013] (by decide +kernel) (by simp [p_2, p_97, p_4013])

theorem p_806783 : Nat.Prime 806783 :=
  prime_of_cert _ 5 [2, 403391] (by decide +kernel) (by simp [p_2, p_403391])

theorem p_919019 : Nat.Prime 919019 :=
  prime_of_cert _ 2 [2, 459509] (by decide +kernel) (by simp [p_2, p_459509])

theorem p_935399 : Nat.Prime 935399 :=
  prime_of_cert _ 11 [2, 467699] (by decide +kernel) (by simp [p_2, p_467699])

theorem p_944887 : Nat.Prime 944887 :=
  prime_of_cert _ 3 [2, 3, 23, 41, 167] (by decide +kernel) (by simp [p_2, p_3, p_23, p_41, p_167])

theorem p_957731 : Nat.Prime 957731 :=
  prime_of_cert _ 6 [2, 5, 95773] (by decide +kernel) (by simp [p_2, p_5, p_95773])

theorem p_1052851 : Nat.Prime 1052851 :=
  prime_of_cert _ 2 [2, 3, 5, 5, 7019] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7019])

theorem p_1068989 : Nat.Prime 1068989 :=
  prime_of_cert _ 2 [2, 2, 179, 1493] (by decide +kernel) (by simp [p_2, p_179, p_1493])

theorem p_1102333 : Nat.Prime 1102333 :=
  prime_of_cert _ 6 [2, 2, 3, 7, 11, 1193] (by decide +kernel) (by simp [p_2, p_3, p_7, p_11, p_1193])

theorem p_1117591 : Nat.Prime 1117591 :=
  prime_of_cert _ 3 [2, 3, 5, 37253] (by decide +kernel) (by simp [p_2, p_3, p_5, p_37253])

theorem p_1124699 : Nat.Prime 1124699 :=
  prime_of_cert _ 2 [2, 562349] (by decide +kernel) (by simp [p_2, p_562349])

theorem p_1135879 : Nat.Prime 1135879 :=
  prime_of_cert _ 3 [2, 3, 23, 8231] (by decide +kernel) (by simp [p_2, p_3, p_23, p_8231])

theorem p_1162529 : Nat.Prime 1162529 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 17, 2137] (by decide +kernel) (by simp [p_2, p_17, p_2137])

theorem p_1225517 : Nat.Prime 1225517 :=
  prime_of_cert _ 2 [2, 2, 151, 2029] (by decide +kernel) (by simp [p_2, p_151, p_2029])

theorem p_1284443 : Nat.Prime 1284443 :=
  prime_of_cert _ 2 [2, 557, 1153] (by decide +kernel) (by simp [p_2, p_557, p_1153])

theorem p_1290167 : Nat.Prime 1290167 :=
  prime_of_cert _ 5 [2, 645083] (by decide +kernel) (by simp [p_2, p_645083])

theorem p_1299187 : Nat.Prime 1299187 :=
  prime_of_cert _ 2 [2, 3, 3, 3, 7, 7, 491] (by decide +kernel) (by simp [p_2, p_3, p_7, p_491])

theorem p_1333601 : Nat.Prime 1333601 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 5, 1667] (by decide +kernel) (by simp [p_2, p_5, p_1667])

theorem p_1350313 : Nat.Prime 1350313 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 56263] (by decide +kernel) (by simp [p_2, p_3, p_56263])

theorem p_1427141 : Nat.Prime 1427141 :=
  prime_of_cert _ 2 [2, 2, 5, 11, 13, 499] (by decide +kernel) (by simp [p_2, p_5, p_11, p_13, p_499])

theorem p_1464149 : Nat.Prime 1464149 :=
  prime_of_cert _ 2 [2, 2, 7, 52291] (by decide +kernel) (by simp [p_2, p_7, p_52291])

theorem p_1468267 : Nat.Prime 1468267 :=
  prime_of_cert _ 3 [2, 3, 244711] (by decide +kernel) (by simp [p_2, p_3, p_244711])

theorem p_1472543 : Nat.Prime 1472543 :=
  prime_of_cert _ 5 [2, 163, 4517] (by decide +kernel) (by simp [p_2, p_163, p_4517])

theorem p_1492901 : Nat.Prime 1492901 :=
  prime_of_cert _ 2 [2, 2, 5, 5, 14929] (by decide +kernel) (by simp [p_2, p_5, p_14929])

theorem p_1542841 : Nat.Prime 1542841 :=
  prime_of_cert _ 19 [2, 2, 2, 3, 5, 13, 23, 43] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_23, p_43])

theorem p_1557889 : Nat.Prime 1557889 :=
  prime_of_cert _ 19 [2, 2, 2, 2, 2, 2, 2, 3, 4057] (by decide +kernel) (by simp [p_2, p_3, p_4057])

theorem p_1577341 : Nat.Prime 1577341 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 3, 5, 23, 127] (by decide +kernel) (by simp [p_2, p_3, p_5, p_23, p_127])

theorem p_1607293 : Nat.Prime 1607293 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 44647] (by decide +kernel) (by simp [p_2, p_3, p_44647])

theorem p_1619837 : Nat.Prime 1619837 :=
  prime_of_cert _ 2 [2, 2, 404959] (by decide +kernel) (by simp [p_2, p_404959])

theorem p_1627849 : Nat.Prime 1627849 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 3, 23, 983] (by decide +kernel) (by simp [p_2, p_3, p_23, p_983])

theorem p_1708163 : Nat.Prime 1708163 :=
  prime_of_cert _ 2 [2, 31, 27551] (by decide +kernel) (by simp [p_2, p_31, p_27551])

theorem p_1778303 : Nat.Prime 1778303 :=
  prime_of_cert _ 5 [2, 17, 193, 271] (by decide +kernel) (by simp [p_2, p_17, p_193, p_271])

theorem p_1880257 : Nat.Prime 1880257 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 7, 1399] (by decide +kernel) (by simp [p_2, p_3, p_7, p_1399])

theorem p_2027587 : Nat.Prime 2027587 :=
  prime_of_cert _ 2 [2, 3, 11, 31, 991] (by decide +kernel) (by simp [p_2, p_3, p_11, p_31, p_991])

theorem p_2158433 : Nat.Prime 2158433 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 37, 1823] (by decide +kernel) (by simp [p_2, p_37, p_1823])

theorem p_2249399 : Nat.Prime 2249399 :=
  prime_of_cert _ 11 [2, 1124699] (by decide +kernel) (by simp [p_2, p_1124699])

theorem p_2321353 : Nat.Prime 2321353 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 3, 11, 977] (by decide +kernel) (by simp [p_2, p_3, p_11, p_977])

theorem p_2329597 : Nat.Prime 2329597 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 163, 397] (by decide +kernel) (by simp [p_2, p_3, p_163, p_397])

theorem p_2468341 : Nat.Prime 2468341 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 3, 5, 7, 653] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_653])

theorem p_2515897 : Nat.Prime 2515897 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 83, 421] (by decide +kernel) (by simp [p_2, p_3, p_83, p_421])

theorem p_2561659 : Nat.Prime 2561659 :=
  prime_of_cert _ 2 [2, 3, 11, 37, 1049] (by decide +kernel) (by simp [p_2, p_3, p_11, p_37, p_1049])

theorem p_2723113 : Nat.Prime 2723113 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 3, 7, 1801] (by decide +kernel) (by simp [p_2, p_3, p_7, p_1801])

theorem p_2785613 : Nat.Prime 2785613 :=
  prime_of_cert _ 2 [2, 2, 696403] (by decide +kernel) (by simp [p_2, p_696403])

theorem p_2966009 : Nat.Prime 2966009 :=
  prime_of_cert _ 3 [2, 2, 2, 229, 1619] (by decide +kernel) (by simp [p_2, p_229, p_1619])

theorem p_3030371 : Nat.Prime 3030371 :=
  prime_of_cert _ 2 [2, 5, 7, 43291] (by decide +kernel) (by simp [p_2, p_5, p_7, p_43291])

theorem p_3115883 : Nat.Prime 3115883 :=
  prime_of_cert _ 2 [2, 7, 11, 20233] (by decide +kernel) (by simp [p_2, p_7, p_11, p_20233])

theorem p_3398047 : Nat.Prime 3398047 :=
  prime_of_cert _ 6 [2, 3, 29, 59, 331] (by decide +kernel) (by simp [p_2, p_3, p_29, p_59, p_331])

theorem p_3726533 : Nat.Prime 3726533 :=
  prime_of_cert _ 2 [2, 2, 499, 1867] (by decide +kernel) (by simp [p_2, p_499, p_1867])

theorem p_3873281 : Nat.Prime 3873281 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 17, 89] (by decide +kernel) (by simp [p_2, p_5, p_17, p_89])

theorem p_3901333 : Nat.Prime 3901333 :=
  prime_of_cert _ 5 [2, 2, 3, 83, 3917] (by decide +kernel) (by simp [p_2, p_3, p_83, p_3917])

theorem p_4783469 : Nat.Prime 4783469 :=
  prime_of_cert _ 2 [2, 2, 181, 6607] (by decide +kernel) (by simp [p_2, p_181, p_6607])

theorem p_5248543 : Nat.Prime 5248543 :=
  prime_of_cert _ 3 [2, 3, 13, 67289] (by decide +kernel) (by simp [p_2, p_3, p_13, p_67289])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_5269633 : Nat.Prime 5269633 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 13723] (by decide +kernel) (by simp [p_2, p_3, p_13723])

theorem p_5410061 : Nat.Prime 5410061 :=
  prime_of_cert _ 2 [2, 2, 5, 19, 23, 619] (by decide +kernel) (by simp [p_2, p_5, p_19, p_23, p_619])

theorem p_5745689 : Nat.Prime 5745689 :=
  prime_of_cert _ 3 [2, 2, 2, 13, 101, 547] (by decide +kernel) (by simp [p_2, p_13, p_101, p_547])

theorem p_5932019 : Nat.Prime 5932019 :=
  prime_of_cert _ 2 [2, 2966009] (by decide +kernel) (by simp [p_2, p_2966009])

theorem p_6180007 : Nat.Prime 6180007 :=
  prime_of_cert _ 5 [2, 3, 7, 269, 547] (by decide +kernel) (by simp [p_2, p_3, p_7, p_269, p_547])

theorem p_6231767 : Nat.Prime 6231767 :=
  prime_of_cert _ 5 [2, 3115883] (by decide +kernel) (by simp [p_2, p_3115883])

theorem p_6253211 : Nat.Prime 6253211 :=
  prime_of_cert _ 6 [2, 5, 631, 991] (by decide +kernel) (by simp [p_2, p_5, p_631, p_991])

theorem p_7044901 : Nat.Prime 7044901 :=
  prime_of_cert _ 13 [2, 2, 3, 5, 5, 23, 1021] (by decide +kernel) (by simp [p_2, p_3, p_5, p_23, p_1021])

theorem p_7300801 : Nat.Prime 7300801 :=
  prime_of_cert _ 31 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 13, 13] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13])

theorem p_7453067 : Nat.Prime 7453067 :=
  prime_of_cert _ 2 [2, 3726533] (by decide +kernel) (by simp [p_2, p_3726533])

theorem p_7612399 : Nat.Prime 7612399 :=
  prime_of_cert _ 6 [2, 3, 3, 422911] (by decide +kernel) (by simp [p_2, p_3, p_422911])

theorem p_7679213 : Nat.Prime 7679213 :=
  prime_of_cert _ 2 [2, 2, 311, 6173] (by decide +kernel) (by simp [p_2, p_311, p_6173])

theorem p_8172607 : Nat.Prime 8172607 :=
  prime_of_cert _ 5 [2, 3, 13, 29, 3613] (by decide +kernel) (by simp [p_2, p_3, p_13, p_29, p_3613])

theorem p_8181931 : Nat.Prime 8181931 :=
  prime_of_cert _ 10 [2, 3, 5, 17, 61, 263] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17, p_61, p_263])

theorem p_8220097 : Nat.Prime 8220097 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 67, 71] (by decide +kernel) (by simp [p_2, p_3, p_67, p_71])

theorem p_9024577 : Nat.Prime 9024577 :=
  prime_of_cert _ 23 [2, 2, 2, 2, 2, 2, 3, 11, 4273] (by decide +kernel) (by simp [p_2, p_3, p_11, p_4273])

theorem p_9050383 : Nat.Prime 9050383 :=
  prime_of_cert _ 3 [2, 3, 3, 11, 43, 1063] (by decide +kernel) (by simp [p_2, p_3, p_11, p_43, p_1063])

theorem p_9079529 : Nat.Prime 9079529 :=
  prime_of_cert _ 3 [2, 2, 2, 31, 31, 1181] (by decide +kernel) (by simp [p_2, p_31, p_1181])

theorem p_9090973 : Nat.Prime 9090973 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 11, 11, 2087] (by decide +kernel) (by simp [p_2, p_3, p_11, p_2087])

theorem p_9178739 : Nat.Prime 9178739 :=
  prime_of_cert _ 2 [2, 37, 71, 1747] (by decide +kernel) (by simp [p_2, p_37, p_71, p_1747])

theorem p_9190873 : Nat.Prime 9190873 :=
  prime_of_cert _ 10 [2, 2, 2, 3, 3, 107, 1193] (by decide +kernel) (by simp [p_2, p_3, p_107, p_1193])

theorem p_9566939 : Nat.Prime 9566939 :=
  prime_of_cert _ 2 [2, 4783469] (by decide +kernel) (by simp [p_2, p_4783469])

theorem p_9681103 : Nat.Prime 9681103 :=
  prime_of_cert _ 3 [2, 3, 3, 211, 2549] (by decide +kernel) (by simp [p_2, p_3, p_211, p_2549])

theorem p_10684537 : Nat.Prime 10684537 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 19, 23431] (by decide +kernel) (by simp [p_2, p_3, p_19, p_23431])

theorem p_10722323 : Nat.Prime 10722323 :=
  prime_of_cert _ 2 [2, 13, 412397] (by decide +kernel) (by simp [p_2, p_13, p_412397])

theorem p_12246463 : Nat.Prime 12246463 :=
  prime_of_cert _ 3 [2, 3, 3, 229, 2971] (by decide +kernel) (by simp [p_2, p_3, p_229, p_2971])

theorem p_12365461 : Nat.Prime 12365461 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 3, 3, 5, 17, 449] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17, p_449])

theorem p_13436497 : Nat.Prime 13436497 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 3, 19, 1637] (by decide +kernel) (by simp [p_2, p_3, p_19, p_1637])

theorem p_13859357 : Nat.Prime 13859357 :=
  prime_of_cert _ 2 [2, 2, 7, 7, 31, 2281] (by decide +kernel) (by simp [p_2, p_7, p_31, p_2281])

theorem p_14922967 : Nat.Prime 14922967 :=
  prime_of_cert _ 3 [2, 3, 31, 80231] (by decide +kernel) (by simp [p_2, p_3, p_31, p_80231])

theorem p_15307951 : Nat.Prime 15307951 :=
  prime_of_cert _ 3 [2, 3, 5, 5, 7, 61, 239] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_61, p_239])

theorem p_16142597 : Nat.Prime 16142597 :=
  prime_of_cert _ 2 [2, 2, 23, 175463] (by decide +kernel) (by simp [p_2, p_23, p_175463])

theorem p_16165867 : Nat.Prime 16165867 :=
  prime_of_cert _ 2 [2, 3, 379, 7109] (by decide +kernel) (by simp [p_2, p_3, p_379, p_7109])

theorem p_17356741 : Nat.Prime 17356741 :=
  prime_of_cert _ 21 [2, 2, 3, 5, 443, 653] (by decide +kernel) (by simp [p_2, p_3, p_5, p_443, p_653])

theorem p_17512639 : Nat.Prime 17512639 :=
  prime_of_cert _ 7 [2, 3, 11, 13, 20411] (by decide +kernel) (by simp [p_2, p_3, p_11, p_13, p_20411])

theorem p_18971497 : Nat.Prime 18971497 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3253] (by decide +kernel) (by simp [p_2, p_3, p_3253])

theorem p_19319441 : Nat.Prime 19319441 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 5, 7, 34499] (by decide +kernel) (by simp [p_2, p_5, p_7, p_34499])

theorem p_19534189 : Nat.Prime 19534189 :=
  prime_of_cert _ 22 [2, 2, 3, 1627849] (by decide +kernel) (by simp [p_2, p_3, p_1627849])

theorem p_19671791 : Nat.Prime 19671791 :=
  prime_of_cert _ 17 [2, 5, 37, 79, 673] (by decide +kernel) (by simp [p_2, p_5, p_37, p_79, p_673])

theorem p_20173409 : Nat.Prime 20173409 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 149, 4231] (by decide +kernel) (by simp [p_2, p_149, p_4231])

theorem p_20388283 : Nat.Prime 20388283 :=
  prime_of_cert _ 5 [2, 3, 3398047] (by decide +kernel) (by simp [p_2, p_3, p_3398047])

theorem p_20914177 : Nat.Prime 20914177 :=
  prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 37] (by decide +kernel) (by simp [p_2, p_3, p_23, p_37])

theorem p_23162723 : Nat.Prime 23162723 :=
  prime_of_cert _ 2 [2, 11, 1052851] (by decide +kernel) (by simp [p_2, p_11, p_1052851])

theorem p_23529983 : Nat.Prime 23529983 :=
  prime_of_cert _ 5 [2, 7, 41, 40993] (by decide +kernel) (by simp [p_2, p_7, p_41, p_40993])

theorem p_24251327 : Nat.Prime 24251327 :=
  prime_of_cert _ 5 [2, 11, 1102333] (by decide +kernel) (by simp [p_2, p_11, p_1102333])

theorem p_26052833 : Nat.Prime 26052833 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 13, 62627] (by decide +kernel) (by simp [p_2, p_13, p_62627])

theorem p_26705557 : Nat.Prime 26705557 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 61, 12161] (by decide +kernel) (by simp [p_2, p_3, p_61, p_12161])

theorem p_27892379 : Nat.Prime 27892379 :=
  prime_of_cert _ 2 [2, 137, 101797] (by decide +kernel) (by simp [p_2, p_137, p_101797])

theorem p_28542821 : Nat.Prime 28542821 :=
  prime_of_cert _ 2 [2, 2, 5, 1427141] (by decide +kernel) (by simp [p_2, p_5, p_1427141])

theorem p_30283073 : Nat.Prime 30283073 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 473173] (by decide +kernel) (by simp [p_2, p_473173])

theorem p_32820211 : Nat.Prime 32820211 :=
  prime_of_cert _ 2 [2, 3, 3, 5, 364669] (by decide +kernel) (by simp [p_2, p_3, p_5, p_364669])

theorem p_38204791 : Nat.Prime 38204791 :=
  prime_of_cert _ 3 [2, 3, 5, 13, 97961] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_97961])

theorem p_39343583 : Nat.Prime 39343583 :=
  prime_of_cert _ 5 [2, 19671791] (by decide +kernel) (by simp [p_2, p_19671791])

theorem p_41102177 : Nat.Prime 41102177 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 1284443] (by decide +kernel) (by simp [p_2, p_1284443])

theorem p_42082657 : Nat.Prime 42082657 :=
  prime_of_cert _ 13 [2, 2, 2, 2, 2, 3, 7, 11, 5693] (by decide +kernel) (by simp [p_2, p_3, p_7, p_11, p_5693])

theorem p_43265273 : Nat.Prime 43265273 :=
  prime_of_cert _ 3 [2, 2, 2, 17, 318127] (by decide +kernel) (by simp [p_2, p_17, p_318127])

theorem p_44395817 : Nat.Prime 44395817 :=
  prime_of_cert _ 3 [2, 2, 2, 1303, 4259] (by decide +kernel) (by simp [p_2, p_1303, p_4259])

theorem p_46417753 : Nat.Prime 46417753 :=
  prime_of_cert _ 13 [2, 2, 2, 3, 3, 3, 17, 12641] (by decide +kernel) (by simp [p_2, p_3, p_17, p_12641])

theorem p_48075341 : Nat.Prime 48075341 :=
  prime_of_cert _ 7 [2, 2, 5, 997, 2411] (by decide +kernel) (by simp [p_2, p_5, p_997, p_2411])

theorem p_48681161 : Nat.Prime 48681161 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 11, 31, 43, 83] (by decide +kernel) (by simp [p_2, p_5, p_11, p_31, p_43, p_83])

theorem p_49753867 : Nat.Prime 49753867 :=
  prime_of_cert _ 2 [2, 3, 17, 487783] (by decide +kernel) (by simp [p_2, p_3, p_17, p_487783])

theorem p_52696331 : Nat.Prime 52696331 :=
  prime_of_cert _ 2 [2, 5, 5269633] (by decide +kernel) (by simp [p_2, p_5, p_5269633])

theorem p_53290799 : Nat.Prime 53290799 :=
  prime_of_cert _ 7 [2, 11, 31, 78139] (by decide +kernel) (by simp [p_2, p_11, p_31, p_78139])

theorem p_54018521 : Nat.Prime 54018521 :=
  prime_of_cert _ 6 [2, 2, 2, 5, 17, 19, 37, 113] (by decide +kernel) (by simp [p_2, p_5, p_17, p_19, p_37, p_113])

theorem p_54147463 : Nat.Prime 54147463 :=
  prime_of_cert _ 19 [2, 3, 9024577] (by decide +kernel) (by simp [p_2, p_3, p_9024577])

theorem p_55784759 : Nat.Prime 55784759 :=
  prime_of_cert _ 7 [2, 27892379] (by decide +kernel) (by simp [p_2, p_27892379])

theorem p_61777741 : Nat.Prime 61777741 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 19, 47, 1153] (by decide +kernel) (by simp [p_2, p_3, p_5, p_19, p_47, p_1153])

theorem p_64516603 : Nat.Prime 64516603 :=
  prime_of_cert _ 2 [2, 3, 1759, 6113] (by decide +kernel) (by simp [p_2, p_3, p_1759, p_6113])

theorem p_69780479 : Nat.Prime 69780479 :=
  prime_of_cert _ 26 [2, 17, 107, 19181] (by decide +kernel) (by simp [p_2, p_17, p_107, p_19181])

theorem p_75783611 : Nat.Prime 75783611 :=
  prime_of_cert _ 2 [2, 5, 7, 409, 2647] (by decide +kernel) (by simp [p_2, p_5, p_7, p_409, p_2647])

theorem p_75996587 : Nat.Prime 75996587 :=
  prime_of_cert _ 2 [2, 3253, 11681] (by decide +kernel) (by simp [p_2, p_3253, p_11681])

theorem p_83656709 : Nat.Prime 83656709 :=
  prime_of_cert _ 2 [2, 2, 20914177] (by decide +kernel) (by simp [p_2, p_20914177])

theorem p_83662309 : Nat.Prime 83662309 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 3, 3, 149, 1733] (by decide +kernel) (by simp [p_2, p_3, p_149, p_1733])

theorem p_87244739 : Nat.Prime 87244739 :=
  prime_of_cert _ 6 [2, 7, 6231767] (by decide +kernel) (by simp [p_2, p_7, p_6231767])

theorem p_88824293 : Nat.Prime 88824293 :=
  prime_of_cert _ 2 [2, 2, 2719, 8167] (by decide +kernel) (by simp [p_2, p_2719, p_8167])

theorem p_89179427 : Nat.Prime 89179427 :=
  prime_of_cert _ 5 [2, 7, 19, 335261] (by decide +kernel) (by simp [p_2, p_7, p_19, p_335261])

theorem p_98160287 : Nat.Prime 98160287 :=
  prime_of_cert _ 5 [2, 7, 499, 14051] (by decide +kernel) (by simp [p_2, p_7, p_499, p_14051])

theorem p_103780321 : Nat.Prime 103780321 :=
  prime_of_cert _ 13 [2, 2, 2, 2, 2, 3, 5, 7, 67, 461] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_67, p_461])

theorem p_126420493 : Nat.Prime 126420493 :=
  prime_of_cert _ 2 [2, 2, 3, 11, 957731] (by decide +kernel) (by simp [p_2, p_3, p_11, p_957731])

theorem p_132613391 : Nat.Prime 132613391 :=
  prime_of_cert _ 7 [2, 5, 7, 13, 61, 2389] (by decide +kernel) (by simp [p_2, p_5, p_7, p_13, p_61, p_2389])

theorem p_135858439 : Nat.Prime 135858439 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 2515897] (by decide +kernel) (by simp [p_2, p_3, p_2515897])

theorem p_167254931 : Nat.Prime 167254931 :=
  prime_of_cert _ 2 [2, 5, 353, 47381] (by decide +kernel) (by simp [p_2, p_5, p_353, p_47381])

theorem p_167709457 : Nat.Prime 167709457 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 37, 31477] (by decide +kernel) (by simp [p_2, p_3, p_37, p_31477])

theorem p_221093647 : Nat.Prime 221093647 :=
  prime_of_cert _ 6 [2, 3, 61, 101, 5981] (by decide +kernel) (by simp [p_2, p_3, p_61, p_101, p_5981])

theorem p_227069393 : Nat.Prime 227069393 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 11, 1290167] (by decide +kernel) (by simp [p_2, p_11, p_1290167])

theorem p_239920631 : Nat.Prime 239920631 :=
  prime_of_cert _ 11 [2, 5, 79, 83, 3659] (by decide +kernel) (by simp [p_2, p_5, p_79, p_83, p_3659])

theorem p_246570481 : Nat.Prime 246570481 :=
  prime_of_cert _ 21 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 2927] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_2927])

theorem p_250165121 : Nat.Prime 250165121 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 390883] (by decide +kernel) (by simp [p_2, p_5, p_390883])

theorem p_250320467 : Nat.Prime 250320467 :=
  prime_of_cert _ 2 [2, 11, 37, 181, 1699] (by decide +kernel) (by simp [p_2, p_11, p_37, p_181, p_1699])

theorem p_261104021 : Nat.Prime 261104021 :=
  prime_of_cert _ 2 [2, 2, 5, 17, 293, 2621] (by decide +kernel) (by simp [p_2, p_5, p_17, p_293, p_2621])

theorem p_265226783 : Nat.Prime 265226783 :=
  prime_of_cert _ 5 [2, 132613391] (by decide +kernel) (by simp [p_2, p_132613391])

theorem p_269422187 : Nat.Prime 269422187 :=
  prime_of_cert _ 2 [2, 11, 12246463] (by decide +kernel) (by simp [p_2, p_11, p_12246463])

theorem p_348688393 : Nat.Prime 348688393 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 13, 1117591] (by decide +kernel) (by simp [p_2, p_3, p_13, p_1117591])

theorem p_372288803 : Nat.Prime 372288803 :=
  prime_of_cert _ 2 [2, 199, 935399] (by decide +kernel) (by simp [p_2, p_199, p_935399])

theorem p_426083677 : Nat.Prime 426083677 :=
  prime_of_cert _ 5 [2, 2, 3, 113, 199, 1579] (by decide +kernel) (by simp [p_2, p_3, p_113, p_199, p_1579])

theorem p_450990257 : Nat.Prime 450990257 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 23, 1225517] (by decide +kernel) (by simp [p_2, p_23, p_1225517])

theorem p_498533759 : Nat.Prime 498533759 :=
  prime_of_cert _ 11 [2, 107, 2329597] (by decide +kernel) (by simp [p_2, p_107, p_2329597])

theorem p_562930799 : Nat.Prime 562930799 :=
  prime_of_cert _ 7 [2, 31, 9079529] (by decide +kernel) (by simp [p_2, p_31, p_9079529])

theorem p_599786069 : Nat.Prime 599786069 :=
  prime_of_cert _ 2 [2, 2, 7, 7, 211, 14503] (by decide +kernel) (by simp [p_2, p_7, p_211, p_14503])

theorem p_612318041 : Nat.Prime 612318041 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 15307951] (by decide +kernel) (by simp [p_2, p_5, p_15307951])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_635123347 : Nat.Prime 635123347 :=
  prime_of_cert _ 2 [2, 3, 11, 13, 740237] (by decide +kernel) (by simp [p_2, p_3, p_11, p_13, p_740237])

theorem p_636992791 : Nat.Prime 636992791 :=
  prime_of_cert _ 3 [2, 3, 5, 7, 757, 4007] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_757, p_4007])

theorem p_712621477 : Nat.Prime 712621477 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 3, 3, 7, 223, 1409] (by decide +kernel) (by simp [p_2, p_3, p_7, p_223, p_1409])

theorem p_794145421 : Nat.Prime 794145421 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 5, 257, 17167] (by decide +kernel) (by simp [p_2, p_3, p_5, p_257, p_17167])

theorem p_805709999 : Nat.Prime 805709999 :=
  prime_of_cert _ 17 [2, 131, 887, 3467] (by decide +kernel) (by simp [p_2, p_131, p_887, p_3467])

theorem p_1001129413 : Nat.Prime 1001129413 :=
  prime_of_cert _ 5 [2, 2, 3, 3121, 26731] (by decide +kernel) (by simp [p_2, p_3, p_3121, p_26731])

theorem p_1037803211 : Nat.Prime 1037803211 :=
  prime_of_cert _ 2 [2, 5, 103780321] (by decide +kernel) (by simp [p_2, p_5, p_103780321])

theorem p_1172309447 : Nat.Prime 1172309447 :=
  prime_of_cert _ 5 [2, 7, 11, 7612399] (by decide +kernel) (by simp [p_2, p_7, p_11, p_7612399])

theorem p_1260775367 : Nat.Prime 1260775367 :=
  prime_of_cert _ 5 [2, 59, 10684537] (by decide +kernel) (by simp [p_2, p_59, p_10684537])

theorem p_1885625713 : Nat.Prime 1885625713 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 3, 47, 278609] (by decide +kernel) (by simp [p_2, p_3, p_47, p_278609])

theorem p_2350089017 : Nat.Prime 2350089017 :=
  prime_of_cert _ 3 [2, 2, 2, 11, 26705557] (by decide +kernel) (by simp [p_2, p_11, p_26705557])

theorem p_2384971469 : Nat.Prime 2384971469 :=
  prime_of_cert _ 3 [2, 2, 11, 11, 83, 59369] (by decide +kernel) (by simp [p_2, p_11, p_83, p_59369])

theorem p_2549104157 : Nat.Prime 2549104157 :=
  prime_of_cert _ 2 [2, 2, 43, 971, 15263] (by decide +kernel) (by simp [p_2, p_43, p_971, p_15263])

theorem p_2610784387 : Nat.Prime 2610784387 :=
  prime_of_cert _ 2 [2, 3, 3, 3, 3, 7, 7, 328897] (by decide +kernel) (by simp [p_2, p_3, p_7, p_328897])

theorem p_3220034791 : Nat.Prime 3220034791 :=
  prime_of_cert _ 12 [2, 3, 5, 7, 31, 43, 11503] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_31, p_43, p_11503])

theorem p_3551917921 : Nat.Prime 3551917921 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 3, 5, 103, 71843] (by decide +kernel) (by simp [p_2, p_3, p_5, p_103, p_71843])

theorem p_3741688361 : Nat.Prime 3741688361 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 1039, 90031] (by decide +kernel) (by simp [p_2, p_5, p_1039, p_90031])

theorem p_4294321783 : Nat.Prime 4294321783 :=
  prime_of_cert _ 5 [2, 3, 419, 1708163] (by decide +kernel) (by simp [p_2, p_3, p_419, p_1708163])

theorem p_4549905229 : Nat.Prime 4549905229 :=
  prime_of_cert _ 2 [2, 2, 3, 11, 17, 2027587] (by decide +kernel) (by simp [p_2, p_3, p_11, p_17, p_2027587])

theorem p_5759824801 : Nat.Prime 5759824801 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 3, 5, 5, 31, 77417] (by decide +kernel) (by simp [p_2, p_3, p_5, p_31, p_77417])

theorem p_6039353641 : Nat.Prime 6039353641 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 5, 4241, 11867] (by decide +kernel) (by simp [p_2, p_3, p_5, p_4241, p_11867])

theorem p_7543740383 : Nat.Prime 7543740383 :=
  prime_of_cert _ 5 [2, 461, 8181931] (by decide +kernel) (by simp [p_2, p_461, p_8181931])

theorem p_7992809647 : Nat.Prime 7992809647 :=
  prime_of_cert _ 3 [2, 3, 163, 8172607] (by decide +kernel) (by simp [p_2, p_3, p_163, p_8172607])

theorem p_9097879589 : Nat.Prime 9097879589 :=
  prime_of_cert _ 3 [2, 2, 7, 7, 46417753] (by decide +kernel) (by simp [p_2, p_7, p_46417753])

theorem p_10046995841 : Nat.Prime 10046995841 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 31, 73, 991] (by decide +kernel) (by simp [p_2, p_5, p_7, p_31, p_73, p_991])

theorem p_10161973553 : Nat.Prime 10161973553 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 635123347] (by decide +kernel) (by simp [p_2, p_635123347])

theorem p_10612495057 : Nat.Prime 10612495057 :=
  prime_of_cert _ 10 [2, 2, 2, 2, 3, 221093647] (by decide +kernel) (by simp [p_2, p_3, p_221093647])

theorem p_10745088481 : Nat.Prime 10745088481 :=
  prime_of_cert _ 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 23, 2207] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_23, p_2207])

theorem p_11899937029 : Nat.Prime 11899937029 :=
  prime_of_cert _ 2 [2, 2, 3, 7, 73, 601, 3229] (by decide +kernel) (by simp [p_2, p_3, p_7, p_73, p_601, p_3229])

theorem p_15096885103 : Nat.Prime 15096885103 :=
  prime_of_cert _ 3 [2, 3, 3, 13, 64516603] (by decide +kernel) (by simp [p_2, p_3, p_13, p_64516603])

theorem p_16474268959 : Nat.Prime 16474268959 :=
  prime_of_cert _ 3 [2, 3, 7, 41, 9566939] (by decide +kernel) (by simp [p_2, p_3, p_7, p_41, p_9566939])

theorem p_19398973163 : Nat.Prime 19398973163 :=
  prime_of_cert _ 2 [2, 139, 69780479] (by decide +kernel) (by simp [p_2, p_139, p_69780479])

theorem p_21311507527 : Nat.Prime 21311507527 :=
  prime_of_cert _ 3 [2, 3, 3551917921] (by decide +kernel) (by simp [p_2, p_3, p_3551917921])

theorem p_23785343341 : Nat.Prime 23785343341 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 11, 31, 1162529] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11, p_31, p_1162529])

theorem p_24356252353 : Nat.Prime 24356252353 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 2, 2, 3, 6037, 21013] (by decide +kernel) (by simp [p_2, p_3, p_6037, p_21013])

theorem p_25933919083 : Nat.Prime 25933919083 :=
  prime_of_cert _ 2 [2, 3, 7883, 548309] (by decide +kernel) (by simp [p_2, p_3, p_7883, p_548309])

theorem p_31789715021 : Nat.Prime 31789715021 :=
  prime_of_cert _ 3 [2, 2, 5, 7, 227069393] (by decide +kernel) (by simp [p_2, p_5, p_7, p_227069393])

theorem p_32811127619 : Nat.Prime 32811127619 :=
  prime_of_cert _ 2 [2, 23, 61, 71, 157, 1049] (by decide +kernel) (by simp [p_2, p_23, p_61, p_71, p_157, p_1049])

theorem p_33178704079 : Nat.Prime 33178704079 :=
  prime_of_cert _ 6 [2, 3, 13, 47, 9050383] (by decide +kernel) (by simp [p_2, p_3, p_13, p_47, p_9050383])

theorem p_36139777133 : Nat.Prime 36139777133 :=
  prime_of_cert _ 2 [2, 2, 6691, 1350313] (by decide +kernel) (by simp [p_2, p_6691, p_1350313])

theorem p_47154085933 : Nat.Prime 47154085933 :=
  prime_of_cert _ 2 [2, 2, 3, 167, 23529983] (by decide +kernel) (by simp [p_2, p_3, p_167, p_23529983])

theorem p_54709619837 : Nat.Prime 54709619837 :=
  prime_of_cert _ 2 [2, 2, 271, 281, 293, 613] (by decide +kernel) (by simp [p_2, p_271, p_281, p_293, p_613])

theorem p_88491314567 : Nat.Prime 88491314567 :=
  prime_of_cert _ 5 [2, 68683, 644201] (by decide +kernel) (by simp [p_2, p_68683, p_644201])

theorem p_98308193563 : Nat.Prime 98308193563 :=
  prime_of_cert _ 2 [2, 3, 3, 3, 3, 2591, 234211] (by decide +kernel) (by simp [p_2, p_3, p_2591, p_234211])

theorem p_99634865129 : Nat.Prime 99634865129 :=
  prime_of_cert _ 3 [2, 2, 2, 40771, 305471] (by decide +kernel) (by simp [p_2, p_40771, p_305471])

theorem p_102115200127 : Nat.Prime 102115200127 :=
  prime_of_cert _ 5 [2, 3, 17, 1001129413] (by decide +kernel) (by simp [p_2, p_3, p_17, p_1001129413])

theorem p_104566588937 : Nat.Prime 104566588937 :=
  prime_of_cert _ 5 [2, 2, 2, 23, 61, 109, 127, 673] (by decide +kernel) (by simp [p_2, p_23, p_61, p_109, p_127, p_673])

theorem p_109207491347 : Nat.Prime 109207491347 :=
  prime_of_cert _ 2 [2, 10093, 5410061] (by decide +kernel) (by simp [p_2, p_10093, p_5410061])

theorem p_132745511881 : Nat.Prime 132745511881 :=
  prime_of_cert _ 7 [2, 2, 2, 3, 3, 3, 3, 5, 191, 214507] (by decide +kernel) (by simp [p_2, p_3, p_5, p_191, p_214507])

theorem p_137252788537 : Nat.Prime 137252788537 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 37861, 151049] (by decide +kernel) (by simp [p_2, p_3, p_37861, p_151049])

theorem p_146137514119 : Nat.Prime 146137514119 :=
  prime_of_cert _ 3 [2, 3, 24356252353] (by decide +kernel) (by simp [p_2, p_3, p_24356252353])

theorem p_190426097753 : Nat.Prime 190426097753 :=
  prime_of_cert _ 6 [2, 2, 2, 11, 3023, 715823] (by decide +kernel) (by simp [p_2, p_11, p_3023, p_715823])

theorem p_205366497781 : Nat.Prime 205366497781 :=
  prime_of_cert _ 6 [2, 2, 3, 5, 577, 5932019] (by decide +kernel) (by simp [p_2, p_3, p_5, p_577, p_5932019])

theorem p_209550681811 : Nat.Prime 209550681811 :=
  prime_of_cert _ 2 [2, 3, 3, 5, 43, 54147463] (by decide +kernel) (by simp [p_2, p_3, p_5, p_43, p_54147463])

theorem p_216844409447 : Nat.Prime 216844409447 :=
  prime_of_cert _ 5 [2, 7, 23, 4157, 161999] (by decide +kernel) (by simp [p_2, p_7, p_23, p_4157, p_161999])

theorem p_231984678383 : Nat.Prime 231984678383 :=
  prime_of_cert _ 5 [2, 31, 3741688361] (by decide +kernel) (by simp [p_2, p_31, p_3741688361])

theorem p_232179903023 : Nat.Prime 232179903023 :=
  prime_of_cert _ 5 [2, 72227, 1607293] (by decide +kernel) (by simp [p_2, p_72227, p_1607293])

theorem p_290933798227 : Nat.Prime 290933798227 :=
  prime_of_cert _ 2 [2, 3, 16001, 3030371] (by decide +kernel) (by simp [p_2, p_3, p_16001, p_3030371])

theorem p_309262793657 : Nat.Prime 309262793657 :=
  prime_of_cert _ 3 [2, 2, 2, 29, 29, 43, 1068989] (by decide +kernel) (by simp [p_2, p_29, p_43, p_1068989])

theorem p_350168782099 : Nat.Prime 350168782099 :=
  prime_of_cert _ 2 [2, 3, 673, 3407, 25453] (by decide +kernel) (by simp [p_2, p_3, p_673, p_3407, p_25453])

theorem p_582040422709 : Nat.Prime 582040422709 :=
  prime_of_cert _ 2 [2, 2, 3, 17, 15031, 189817] (by decide +kernel) (by simp [p_2, p_3, p_17, p_15031, p_189817])

theorem p_659156450503 : Nat.Prime 659156450503 :=
  prime_of_cert _ 5 [2, 3, 11, 79, 126420493] (by decide +kernel) (by simp [p_2, p_3, p_11, p_79, p_126420493])

theorem p_660142121921 : Nat.Prime 660142121921 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 5, 2557, 806783] (by decide +kernel) (by simp [p_2, p_5, p_2557, p_806783])

theorem p_716673892031 : Nat.Prime 716673892031 :=
  prime_of_cert _ 11 [2, 5, 191, 211, 1778303] (by decide +kernel) (by simp [p_2, p_5, p_191, p_211, p_1778303])

theorem p_739401136769 : Nat.Prime 739401136769 :=
  prime_of_cert _ 6 [2, 2, 2, 2, 2, 2, 2, 7, 20887, 39509] (by decide +kernel) (by simp [p_2, p_7, p_20887, p_39509])

theorem p_753401351957 : Nat.Prime 753401351957 :=
  prime_of_cert _ 2 [2, 2, 11, 29, 379, 1557889] (by decide +kernel) (by simp [p_2, p_11, p_29, p_379, p_1557889])

theorem p_823516731223 : Nat.Prime 823516731223 :=
  prime_of_cert _ 5 [2, 3, 137252788537] (by decide +kernel) (by simp [p_2, p_3, p_137252788537])

theorem p_923809324001 : Nat.Prime 923809324001 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 5, 5, 107, 2158433] (by decide +kernel) (by simp [p_2, p_5, p_107, p_2158433])

theorem p_1092354531857 : Nat.Prime 1092354531857 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 7, 211, 1571, 29423] (by decide +kernel) (by simp [p_2, p_7, p_211, p_1571, p_29423])

theorem p_1544544589397 : Nat.Prime 1544544589397 :=
  prime_of_cert _ 2 [2, 2, 42013, 9190873] (by decide +kernel) (by simp [p_2, p_42013, p_9190873])

theorem p_1753650169429 : Nat.Prime 1753650169429 :=
  prime_of_cert _ 13 [2, 2, 3, 146137514119] (by decide +kernel) (by simp [p_2, p_3, p_146137514119])

theorem p_1867572675797 : Nat.Prime 1867572675797 :=
  prime_of_cert _ 2 [2, 2, 83, 149, 4759, 7933] (by decide +kernel) (by simp [p_2, p_83, p_149, p_4759, p_7933])

theorem p_2869847648243 : Nat.Prime 2869847648243 :=
  prime_of_cert _ 2 [2, 269, 397, 13436497] (by decide +kernel) (by simp [p_2, p_269, p_397, p_13436497])

theorem p_3212936137013 : Nat.Prime 3212936137013 :=
  prime_of_cert _ 2 [2, 2, 7, 19, 6039353641] (by decide +kernel) (by simp [p_2, p_7, p_19, p_6039353641])

theorem p_3447350570831 : Nat.Prime 3447350570831 :=
  prime_of_cert _ 26 [2, 5, 563, 612318041] (by decide +kernel) (by simp [p_2, p_5, p_563, p_612318041])

theorem p_4770291900631 : Nat.Prime 4770291900631 :=
  prime_of_cert _ 3 [2, 3, 5, 19, 39239, 213281] (by decide +kernel) (by simp [p_2, p_3, p_5, p_19, p_39239, p_213281])

theorem p_5387282110823 : Nat.Prime 5387282110823 :=
  prime_of_cert _ 5 [2, 278237, 9681103] (by decide +kernel) (by simp [p_2, p_278237, p_9681103])

theorem p_5600748293801 : Nat.Prime 5600748293801 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 5, 11, 31, 61, 557, 2417] (by decide +kernel) (by simp [p_2, p_5, p_11, p_31, p_61, p_557, p_2417])

theorem p_6151891295773 : Nat.Prime 6151891295773 :=
  prime_of_cert _ 2 [2, 2, 3, 3, 5987, 28542821] (by decide +kernel) (by simp [p_2, p_3, p_5987, p_28542821])

theorem p_6425872274027 : Nat.Prime 6425872274027 :=
  prime_of_cert _ 2 [2, 3212936137013] (by decide +kernel) (by simp [p_2, p_3212936137013])

theorem p_10143887641633 : Nat.Prime 10143887641633 :=
  prime_of_cert _ 10 [2, 2, 2, 2, 2, 3, 3, 421, 83662309] (by decide +kernel) (by simp [p_2, p_3, p_421, p_83662309])

theorem p_10613130748447 : Nat.Prime 10613130748447 :=
  prime_of_cert _ 3 [2, 3, 83, 21311507527] (by decide +kernel) (by simp [p_2, p_3, p_83, p_21311507527])

theorem p_12896564104927 : Nat.Prime 12896564104927 :=
  prime_of_cert _ 3 [2, 3, 3, 103, 601, 2269, 5101] (by decide +kernel) (by simp [p_2, p_3, p_103, p_601, p_2269, p_5101])

theorem p_20011394980411 : Nat.Prime 20011394980411 :=
  prime_of_cert _ 10 [2, 3, 5, 72673, 9178739] (by decide +kernel) (by simp [p_2, p_3, p_5, p_72673, p_9178739])

theorem p_23482824960677 : Nat.Prime 23482824960677 :=
  prime_of_cert _ 2 [2, 2, 3739, 5381, 291791] (by decide +kernel) (by simp [p_2, p_3739, p_5381, p_291791])

theorem p_27752867841511 : Nat.Prime 27752867841511 :=
  prime_of_cert _ 6 [2, 3, 3, 3, 5, 7, 7, 37, 467, 121403] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_37, p_467, p_121403])

theorem p_32037188474099 : Nat.Prime 32037188474099 :=
  prime_of_cert _ 2 [2, 2561659, 6253211] (by decide +kernel) (by simp [p_2, p_2561659, p_6253211])

theorem p_58347373318973 : Nat.Prime 58347373318973 :=
  prime_of_cert _ 2 [2, 2, 761, 1087, 1559, 11311] (by decide +kernel) (by simp [p_2, p_761, p_1087, p_1559, p_11311])

theorem p_60937780171627 : Nat.Prime 60937780171627 :=
  prime_of_cert _ 2 [2, 3, 3, 31, 109207491347] (by decide +kernel) (by simp [p_2, p_3, p_31, p_109207491347])

theorem p_71929950549151 : Nat.Prime 71929950549151 :=
  prime_of_cert _ 3 [2, 3, 5, 5, 97, 12703, 389171] (by decide +kernel) (by simp [p_2, p_3, p_5, p_97, p_12703, p_389171])

theorem p_82479128846683 : Nat.Prime 82479128846683 :=
  prime_of_cert _ 2 [2, 3, 257953, 53290799] (by decide +kernel) (by simp [p_2, p_3, p_257953, p_53290799])

theorem p_86537616485821 : Nat.Prime 86537616485821 :=
  prime_of_cert _ 10 [2, 2, 3, 5, 443, 1319, 2468341] (by decide +kernel) (by simp [p_2, p_3, p_5, p_443, p_1319, p_2468341])

theorem p_87110664205189 : Nat.Prime 87110664205189 :=
  prime_of_cert _ 2 [2, 2, 3, 13, 41, 3491, 3901333] (by decide +kernel) (by simp [p_2, p_3, p_13, p_41, p_3491, p_3901333])

theorem p_119505104158771 : Nat.Prime 119505104158771 :=
  prime_of_cert _ 2 [2, 3, 3, 5, 11, 2719, 44395817] (by decide +kernel) (by simp [p_2, p_3, p_5, p_11, p_2719, p_44395817])

theorem p_152606037513157 : Nat.Prime 152606037513157 :=
  prime_of_cert _ 2 [2, 2, 3, 17, 560939, 1333601] (by decide +kernel) (by simp [p_2, p_3, p_17, p_560939, p_1333601])

theorem p_171292020312653 : Nat.Prime 171292020312653 :=
  prime_of_cert _ 2 [2, 2, 5745689, 7453067] (by decide +kernel) (by simp [p_2, p_5745689, p_7453067])

theorem p_187862599685417 : Nat.Prime 187862599685417 :=
  prime_of_cert _ 3 [2, 2, 2, 23482824960677] (by decide +kernel) (by simp [p_2, p_23482824960677])

theorem p_191517069994561 : Nat.Prime 191517069994561 :=
  prime_of_cert _ 14 [2, 2, 2, 2, 2, 2, 3, 3, 5, 17, 37, 47, 2249399] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17, p_37, p_47, p_2249399])

theorem p_201062946718741 : Nat.Prime 201062946718741 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 101, 33178704079] (by decide +kernel) (by simp [p_2, p_3, p_5, p_101, p_33178704079])

theorem p_224528279811049 : Nat.Prime 224528279811049 :=
  prime_of_cert _ 17 [2, 2, 2, 3, 3, 3, 19, 54709619837] (by decide +kernel) (by simp [p_2, p_3, p_19, p_54709619837])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_255135905563037 : Nat.Prime 255135905563037 :=
  prime_of_cert _ 2 [2, 2, 89, 716673892031] (by decide +kernel) (by simp [p_2, p_89, p_716673892031])

theorem p_261910525153181 : Nat.Prime 261910525153181 :=
  prime_of_cert _ 2 [2, 2, 5, 944887, 13859357] (by decide +kernel) (by simp [p_2, p_5, p_944887, p_13859357])

theorem p_319987627141339 : Nat.Prime 319987627141339 :=
  prime_of_cert _ 2 [2, 3, 3, 13, 29, 47154085933] (by decide +kernel) (by simp [p_2, p_3, p_13, p_29, p_47154085933])

theorem p_383759063780657 : Nat.Prime 383759063780657 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 97, 9491, 26052833] (by decide +kernel) (by simp [p_2, p_97, p_9491, p_26052833])

theorem p_529798943894057 : Nat.Prime 529798943894057 :=
  prime_of_cert _ 3 [2, 2, 2, 117643, 562930799] (by decide +kernel) (by simp [p_2, p_117643, p_562930799])

theorem p_959413599333781 : Nat.Prime 959413599333781 :=
  prime_of_cert _ 10 [2, 2, 3, 5, 503, 31789715021] (by decide +kernel) (by simp [p_2, p_3, p_5, p_503, p_31789715021])

theorem p_995326240259531 : Nat.Prime 995326240259531 :=
  prime_of_cert _ 2 [2, 5, 151, 659156450503] (by decide +kernel) (by simp [p_2, p_5, p_151, p_659156450503])

theorem p_1031141994440603 : Nat.Prime 1031141994440603 :=
  prime_of_cert _ 2 [2, 11, 71, 660142121921] (by decide +kernel) (by simp [p_2, p_11, p_71, p_660142121921])

theorem p_1733720340530771 : Nat.Prime 1733720340530771 :=
  prime_of_cert _ 2 [2, 5, 109, 199, 7992809647] (by decide +kernel) (by simp [p_2, p_5, p_109, p_199, p_7992809647])

theorem p_1804953284200309 : Nat.Prime 1804953284200309 :=
  prime_of_cert _ 2 [2, 2, 3, 11, 47, 290933798227] (by decide +kernel) (by simp [p_2, p_3, p_11, p_47, p_290933798227])

theorem p_2228660604134101 : Nat.Prime 2228660604134101 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 3, 3, 5, 5, 2803, 98160287] (by decide +kernel) (by simp [p_2, p_3, p_5, p_2803, p_98160287])

theorem p_2323227108979691 : Nat.Prime 2323227108979691 :=
  prime_of_cert _ 6 [2, 5, 51061, 4549905229] (by decide +kernel) (by simp [p_2, p_5, p_51061, p_4549905229])

theorem p_2489432920212607 : Nat.Prime 2489432920212607 :=
  prime_of_cert _ 5 [2, 3, 1787, 232179903023] (by decide +kernel) (by simp [p_2, p_3, p_1787, p_232179903023])

theorem p_4401101374584973 : Nat.Prime 4401101374584973 :=
  prime_of_cert _ 2 [2, 2, 3, 83, 71527, 61777741] (by decide +kernel) (by simp [p_2, p_3, p_83, p_71527, p_61777741])

theorem p_6580844350862303 : Nat.Prime 6580844350862303 :=
  prime_of_cert _ 5 [2, 59, 733847, 75996587] (by decide +kernel) (by simp [p_2, p_59, p_733847, p_75996587])

theorem p_12614926951206269 : Nat.Prime 12614926951206269 :=
  prime_of_cert _ 2 [2, 2, 13, 305479, 794145421] (by decide +kernel) (by simp [p_2, p_13, p_305479, p_794145421])

theorem p_14435987922168443 : Nat.Prime 14435987922168443 :=
  prime_of_cert _ 2 [2, 7, 1031141994440603] (by decide +kernel) (by simp [p_2, p_7, p_1031141994440603])

theorem p_15180658946590499 : Nat.Prime 15180658946590499 :=
  prime_of_cert _ 2 [2, 20388283, 372288803] (by decide +kernel) (by simp [p_2, p_20388283, p_372288803])

theorem p_21301621327040617 : Nat.Prime 21301621327040617 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 3, 17, 67, 16091, 16142597] (by decide +kernel) (by simp [p_2, p_3, p_17, p_67, p_16091, p_16142597])

theorem p_32291368972273063 : Nat.Prime 32291368972273063 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 3, 37, 5387282110823] (by decide +kernel) (by simp [p_2, p_3, p_37, p_5387282110823])

theorem p_48661773238120327 : Nat.Prime 48661773238120327 :=
  prime_of_cert _ 3 [2, 3, 79423, 102115200127] (by decide +kernel) (by simp [p_2, p_3, p_79423, p_102115200127])

theorem p_48841170941293747 : Nat.Prime 48841170941293747 :=
  prime_of_cert _ 2 [2, 3, 29, 18593, 15096885103] (by decide +kernel) (by simp [p_2, p_3, p_29, p_18593, p_15096885103])

theorem p_104902849998517049 : Nat.Prime 104902849998517049 :=
  prime_of_cert _ 3 [2, 2, 2, 67, 953, 205366497781] (by decide +kernel) (by simp [p_2, p_67, p_953, p_205366497781])

theorem p_364335814718171977 : Nat.Prime 364335814718171977 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 15180658946590499] (by decide +kernel) (by simp [p_2, p_3, p_15180658946590499])

theorem p_372932356854939397 : Nat.Prime 372932356854939397 :=
  prime_of_cert _ 2 [2, 2, 3, 1553, 20011394980411] (by decide +kernel) (by simp [p_2, p_3, p_1553, p_20011394980411])

theorem p_558924276862330259 : Nat.Prime 558924276862330259 :=
  prime_of_cert _ 2 [2, 11, 702983, 36139777133] (by decide +kernel) (by simp [p_2, p_11, p_702983, p_36139777133])

theorem p_1336058354595820969 : Nat.Prime 1336058354595820969 :=
  prime_of_cert _ 53 [2, 2, 2, 3, 3, 3, 3, 7, 47, 191, 32811127619] (by decide +kernel) (by simp [p_2, p_3, p_7, p_47, p_191, p_32811127619])

theorem p_1557458973504929191 : Nat.Prime 1557458973504929191 :=
  prime_of_cert _ 7 [2, 3, 5, 17, 643, 28319, 167709457] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17, p_643, p_28319, p_167709457])

theorem p_1890915010071811001 : Nat.Prime 1890915010071811001 :=
  prime_of_cert _ 6 [2, 2, 2, 5, 5, 5, 103, 443, 2777, 14922967] (by decide +kernel) (by simp [p_2, p_5, p_103, p_443, p_2777, p_14922967])

theorem p_1911993932099080729 : Nat.Prime 1911993932099080729 :=
  prime_of_cert _ 19 [2, 2, 2, 3, 3, 3931, 26987, 250320467] (by decide +kernel) (by simp [p_2, p_3, p_3931, p_26987, p_250320467])

theorem p_2245176045367185199 : Nat.Prime 2245176045367185199 :=
  prime_of_cert _ 3 [2, 3, 47, 1669, 4770291900631] (by decide +kernel) (by simp [p_2, p_3, p_47, p_1669, p_4770291900631])

theorem p_2331501657557932817 : Nat.Prime 2331501657557932817 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 11, 59, 224528279811049] (by decide +kernel) (by simp [p_2, p_11, p_59, p_224528279811049])

theorem p_3343961361642754271 : Nat.Prime 3343961361642754271 :=
  prime_of_cert _ 22 [2, 5, 11, 17, 47, 821, 1213, 38204791] (by decide +kernel) (by simp [p_2, p_5, p_11, p_17, p_47, p_821, p_1213, p_38204791])

theorem p_3859185707546497663 : Nat.Prime 3859185707546497663 :=
  prime_of_cert _ 5 [2, 3, 2521, 255135905563037] (by decide +kernel) (by simp [p_2, p_3, p_2521, p_255135905563037])

theorem p_4180464921714757177 : Nat.Prime 4180464921714757177 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 15217, 45757, 250165121] (by decide +kernel) (by simp [p_2, p_3, p_15217, p_45757, p_250165121])

theorem p_4330758124853822807 : Nat.Prime 4330758124853822807 :=
  prime_of_cert _ 5 [2, 107, 1129, 107171, 167254931] (by decide +kernel) (by simp [p_2, p_107, p_1129, p_107171, p_167254931])

theorem p_6110158119070241003 : Nat.Prime 6110158119070241003 :=
  prime_of_cert _ 2 [2, 13, 59, 5387, 739401136769] (by decide +kernel) (by simp [p_2, p_13, p_59, p_5387, p_739401136769])

theorem p_6687922723285508543 : Nat.Prime 6687922723285508543 :=
  prime_of_cert _ 5 [2, 3343961361642754271] (by decide +kernel) (by simp [p_2, p_3343961361642754271])

theorem p_6707091322347963109 : Nat.Prime 6707091322347963109 :=
  prime_of_cert _ 6 [2, 2, 3, 558924276862330259] (by decide +kernel) (by simp [p_2, p_3, p_558924276862330259])

theorem p_9622636802757351917 : Nat.Prime 9622636802757351917 :=
  prime_of_cert _ 2 [2, 2, 27799, 86537616485821] (by decide +kernel) (by simp [p_2, p_27799, p_86537616485821])

theorem p_16695683007292553951 : Nat.Prime 16695683007292553951 :=
  prime_of_cert _ 14 [2, 5, 5, 7, 7, 29333, 83399, 2785613] (by decide +kernel) (by simp [p_2, p_5, p_7, p_29333, p_83399, p_2785613])

theorem p_16932627171761495329 : Nat.Prime 16932627171761495329 :=
  prime_of_cert _ 13 [2, 2, 2, 2, 2, 3, 3, 37, 7583, 209550681811] (by decide +kernel) (by simp [p_2, p_3, p_37, p_7583, p_209550681811])

theorem p_20337552847102635799 : Nat.Prime 20337552847102635799 :=
  prime_of_cert _ 3 [2, 3, 769, 7573, 582040422709] (by decide +kernel) (by simp [p_2, p_3, p_769, p_7573, p_582040422709])

theorem p_21301621327040617001 : Nat.Prime 21301621327040617001 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 5, 5, 21301621327040617] (by decide +kernel) (by simp [p_2, p_5, p_21301621327040617])

theorem p_22892292555470197967 : Nat.Prime 22892292555470197967 :=
  prime_of_cert _ 5 [2, 23, 107, 2251, 393671, 5248543] (by decide +kernel) (by simp [p_2, p_23, p_107, p_2251, p_393671, p_5248543])

theorem p_35949894650073888413 : Nat.Prime 35949894650073888413 :=
  prime_of_cert _ 2 [2, 2, 696889, 12896564104927] (by decide +kernel) (by simp [p_2, p_696889, p_12896564104927])

theorem p_48891974610765245279 : Nat.Prime 48891974610765245279 :=
  prime_of_cert _ 11 [2, 11, 37, 157, 9090973, 42082657] (by decide +kernel) (by simp [p_2, p_11, p_37, p_157, p_9090973, p_42082657])

theorem p_68510549372492240921 : Nat.Prime 68510549372492240921 :=
  prime_of_cert _ 7 [2, 2, 2, 5, 71, 26113, 923809324001] (by decide +kernel) (by simp [p_2, p_5, p_71, p_26113, p_923809324001])

theorem p_161355370214315999471 : Nat.Prime 161355370214315999471 :=
  prime_of_cert _ 35 [2, 5, 7, 13457, 171292020312653] (by decide +kernel) (by simp [p_2, p_5, p_7, p_13457, p_171292020312653])

theorem p_233630818011939272329 : Nat.Prime 233630818011939272329 :=
  prime_of_cert _ 13 [2, 2, 2, 3, 3, 19, 2927, 58347373318973] (by decide +kernel) (by simp [p_2, p_3, p_19, p_2927, p_58347373318973])

theorem p_321214980592645562473 : Nat.Prime 321214980592645562473 :=
  prime_of_cert _ 11 [2, 2, 2, 3, 7, 1911993932099080729] (by decide +kernel) (by simp [p_2, p_3, p_7, p_1911993932099080729])

theorem p_754900528343177216093 : Nat.Prime 754900528343177216093 :=
  prime_of_cert _ 2 [2, 2, 23497, 30283073, 265226783] (by decide +kernel) (by simp [p_2, p_23497, p_30283073, p_265226783])

theorem p_910512180320436064687 : Nat.Prime 910512180320436064687 :=
  prime_of_cert _ 3 [2, 3, 7, 37, 83, 2357, 185267, 16165867] (by decide +kernel) (by simp [p_2, p_3, p_7, p_37, p_83, p_2357, p_185267, p_16165867])

theorem p_1558985693947350688469 : Nat.Prime 1558985693947350688469 :=
  prime_of_cert _ 2 [2, 2, 19, 1299187, 1472543, 10722323] (by decide +kernel) (by simp [p_2, p_19, p_1299187, p_1472543, p_10722323])

theorem p_2253473390269690061813 : Nat.Prime 2253473390269690061813 :=
  prime_of_cert _ 2 [2, 2, 19, 283, 41102177, 2549104157] (by decide +kernel) (by simp [p_2, p_19, p_283, p_41102177, p_2549104157])

theorem p_2516639397290092253449 : Nat.Prime 2516639397290092253449 :=
  prime_of_cert _ 11 [2, 2, 2, 3, 3, 47, 107, 683957, 10161973553] (by decide +kernel) (by simp [p_2, p_3, p_47, p_107, p_683957, p_10161973553])

theorem p_2569663660108546620587 : Nat.Prime 2569663660108546620587 :=
  prime_of_cert _ 2 [2, 11, 1172309447, 99634865129] (by decide +kernel) (by simp [p_2, p_11, p_1172309447, p_99634865129])

theorem p_6790146188125299054191 : Nat.Prime 6790146188125299054191 :=
  prime_of_cert _ 11 [2, 5, 67, 426083677, 23785343341] (by decide +kernel) (by simp [p_2, p_5, p_67, p_426083677, p_23785343341])

theorem p_12713596002720275236507 : Nat.Prime 12713596002720275236507 :=
  prime_of_cert _ 14 [2, 3, 3, 6733, 104902849998517049] (by decide +kernel) (by simp [p_2, p_3, p_6733, p_104902849998517049])

theorem p_16985770271670874537403 : Nat.Prime 16985770271670874537403 :=
  prime_of_cert _ 2 [2, 7, 7, 11, 17, 600091, 1544544589397] (by decide +kernel) (by simp [p_2, p_7, p_11, p_17, p_600091, p_1544544589397])

theorem p_25009905936047385419263 : Nat.Prime 25009905936047385419263 :=
  prime_of_cert _ 5 [2, 3, 3, 7, 17, 19, 23, 101, 29077, 9097879589] (by decide +kernel) (by simp [p_2, p_3, p_7, p_17, p_19, p_23, p_101, p_29077, p_9097879589])

theorem p_41153014758668223325561 : Nat.Prime 41153014758668223325561 :=
  prime_of_cert _ 14 [2, 2, 2, 3, 5, 347, 397, 2489432920212607] (by decide +kernel) (by simp [p_2, p_3, p_5, p_347, p_397, p_2489432920212607])

theorem p_325927017030014354601169 : Nat.Prime 325927017030014354601169 :=
  prime_of_cert _ 11 [2, 2, 2, 2, 3, 6790146188125299054191] (by decide +kernel) (by simp [p_2, p_3, p_6790146188125299054191])

theorem p_346094824056311852840119 : Nat.Prime 346094824056311852840119 :=
  prime_of_cert _ 7 [2, 3, 37, 1558985693947350688469] (by decide +kernel) (by simp [p_2, p_3, p_37, p_1558985693947350688469])

theorem p_420563865840707323684129 : Nat.Prime 420563865840707323684129 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 3, 139, 135858439, 231984678383] (by decide +kernel) (by simp [p_2, p_3, p_139, p_135858439, p_231984678383])

theorem p_469148835329732034924683 : Nat.Prime 469148835329732034924683 :=
  prime_of_cert _ 2 [2, 61, 119087, 32291368972273063] (by decide +kernel) (by simp [p_2, p_61, p_119087, p_32291368972273063])

theorem p_712356070078849623715031 : Nat.Prime 712356070078849623715031 :=
  prime_of_cert _ 7 [2, 5, 31, 47, 48891974610765245279] (by decide +kernel) (by simp [p_2, p_5, p_31, p_47, p_48891974610765245279])

theorem p_750445272536672810223811 : Nat.Prime 750445272536672810223811 :=
  prime_of_cert _ 3 [2, 3, 3, 5, 23, 53, 19534189, 350168782099] (by decide +kernel) (by simp [p_2, p_3, p_5, p_23, p_53, p_19534189, p_350168782099])

theorem p_925882829960838789389951 : Nat.Prime 925882829960838789389951 :=
  prime_of_cert _ 23 [2, 5, 5, 17, 113, 229, 8467, 402053, 12365461] (by decide +kernel) (by simp [p_2, p_5, p_17, p_113, p_229, p_8467, p_402053, p_12365461])

theorem p_1062690453830337638939999 : Nat.Prime 1062690453830337638939999 :=
  prime_of_cert _ 7 [2, 487, 577, 1890915010071811001] (by decide +kernel) (by simp [p_2, p_487, p_577, p_1890915010071811001])

theorem p_4327233136265636308508947 : Nat.Prime 4327233136265636308508947 :=
  prime_of_cert _ 2 [2, 3, 107837, 6687922723285508543] (by decide +kernel) (by simp [p_2, p_3, p_107837, p_6687922723285508543])

theorem p_5026319600495873107927333 : Nat.Prime 5026319600495873107927333 :=
  prime_of_cert _ 5 [2, 2, 3, 1847, 17977, 12614926951206269] (by decide +kernel) (by simp [p_2, p_3, p_1847, p_17977, p_12614926951206269])

theorem p_6452999950170603001445291 : Nat.Prime 6452999950170603001445291 :=
  prime_of_cert _ 2 [2, 5, 1451, 418027, 1492901, 712621477] (by decide +kernel) (by simp [p_2, p_5, p_1451, p_418027, p_1492901, p_712621477])

theorem p_7399486816617047305160311 : Nat.Prime 7399486816617047305160311 :=
  prime_of_cert _ 3 [2, 3, 5, 19, 650567, 1880257, 10612495057] (by decide +kernel) (by simp [p_2, p_3, p_5, p_19, p_650567, p_1880257, p_10612495057])

theorem p_21546356970887502354694417 : Nat.Prime 21546356970887502354694417 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 450990257, 995326240259531] (by decide +kernel) (by simp [p_2, p_3, p_450990257, p_995326240259531])

theorem p_36066905042540164301377249 : Nat.Prime 36066905042540164301377249 :=
  prime_of_cert _ 7 [2, 2, 2, 2, 2, 3, 607, 19319441, 32037188474099] (by decide +kernel) (by simp [p_2, p_3, p_607, p_19319441, p_32037188474099])

theorem p_42893517484110064632747571 : Nat.Prime 42893517484110064632747571 :=
  prime_of_cert _ 11 [2, 3, 3, 5, 109, 191, 22892292555470197967] (by decide +kernel) (by simp [p_2, p_3, p_5, p_109, p_191, p_22892292555470197967])

theorem p_55502866213423352006219597 : Nat.Prime 55502866213423352006219597 :=
  prime_of_cert _ 2 [2, 2, 11, 11149, 32820211, 3447350570831] (by decide +kernel) (by simp [p_2, p_11, p_11149, p_32820211, p_3447350570831])

theorem p_79276077416961935750392111 : Nat.Prime 79276077416961935750392111 :=
  prime_of_cert _ 3 [2, 3, 3, 3, 5, 7, 37, 1037803211, 1092354531857] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_37, p_1037803211, p_1092354531857])

theorem p_99189286942363930572797059 : Nat.Prime 99189286942363930572797059 :=
  prime_of_cert _ 2 [2, 3, 661, 25009905936047385419263] (by decide +kernel) (by simp [p_2, p_3, p_661, p_25009905936047385419263])

theorem p_650654004825273470971502257 : Nat.Prime 650654004825273470971502257 :=
  prime_of_cert _ 5 [2, 2, 2, 2, 3, 11, 17987, 68510549372492240921] (by decide +kernel) (by simp [p_2, p_3, p_11, p_17987, p_68510549372492240921])

theorem p_2542583353064557480672811497 : Nat.Prime 2542583353064557480672811497 :=
  prime_of_cert _ 5 [2, 2, 2, 3, 9629, 22343, 334777, 540157, 2723113] (by decide +kernel) (by simp [p_2, p_3, p_9629, p_22343, p_334777, p_540157, p_2723113])

theorem p_2572102501631210156925283879 : Nat.Prime 2572102501631210156925283879 :=
  prime_of_cert _ 3 [2, 3, 463, 925882829960838789389951] (by decide +kernel) (by simp [p_2, p_3, p_463, p_925882829960838789389951])

theorem p_4354639489530572748170907607 : Nat.Prime 4354639489530572748170907607 :=
  prime_of_cert _ 3 [2, 3, 7, 13, 17, 469148835329732034924683] (by decide +kernel) (by simp [p_2, p_3, p_7, p_13, p_17, p_469148835329732034924683])

theorem p_28597822254650653805374607659 : Nat.Prime 28597822254650653805374607659 :=
  prime_of_cert _ 10 [2, 3, 181, 252761, 55784759, 1867572675797] (by decide +kernel) (by simp [p_2, p_3, p_181, p_252761, p_55784759, p_1867572675797])

theorem p_37623704782842684259858354631 : Nat.Prime 37623704782842684259858354631 :=
  prime_of_cert _ 17 [2, 5, 1464149, 2569663660108546620587] (by decide +kernel) (by simp [p_2, p_5, p_1464149, p_2569663660108546620587])

theorem p_51796980641099666612852095591 : Nat.Prime 51796980641099666612852095591 :=
  prime_of_cert _ 12 [2, 3, 3, 5, 7, 19, 4327233136265636308508947] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_19, p_4327233136265636308508947])

theorem p_61161476453575706271321212159 : Nat.Prime 61161476453575706271321212159 :=
  prime_of_cert _ 7 [2, 47, 650654004825273470971502257] (by decide +kernel) (by simp [p_2, p_47, p_650654004825273470971502257])

theorem p_223747335069681058299207411737 : Nat.Prime 223747335069681058299207411737 :=
  prime_of_cert _ 3 [2, 2, 2, 11, 2542583353064557480672811497] (by decide +kernel) (by simp [p_2, p_11, p_2542583353064557480672811497])

theorem p_271429553155235702038230132877 : Nat.Prime 271429553155235702038230132877 :=
  prime_of_cert _ 34 [2, 2, 3, 31, 10143887641633, 71929950549151] (by decide +kernel) (by simp [p_2, p_3, p_31, p_10143887641633, p_71929950549151])

theorem p_349581441614408884717779775057 : Nat.Prime 349581441614408884717779775057 :=
  prime_of_cert _ 15 [2, 2, 2, 2, 3, 7, 7, 17, 19, 23, 107, 103681, 151549, 11899937029] (by decide +kernel) (by simp [p_2, p_3, p_7, p_17, p_19, p_23, p_107, p_103681, p_151549, p_11899937029])

theorem p_933959057443321466849084076043 : Nat.Prime 933959057443321466849084076043 :=
  prime_of_cert _ 2 [2, 3, 3, 11, 476477, 52696331, 187862599685417] (by decide +kernel) (by simp [p_2, p_3, p_11, p_476477, p_52696331, p_187862599685417])

theorem p_1148252448208658339263248189149 : Nat.Prime 1148252448208658339263248189149 :=
  prime_of_cert _ 2 [2, 2, 271, 1487, 712356070078849623715031] (by decide +kernel) (by simp [p_2, p_271, p_1487, p_712356070078849623715031])

theorem p_1164908893837385464219247220137 : Nat.Prime 1164908893837385464219247220137 :=
  prime_of_cert _ 3 [2, 2, 2, 83, 778523, 2253473390269690061813] (by decide +kernel) (by simp [p_2, p_83, p_778523, p_2253473390269690061813])

theorem p_1709128369211653937195627140013 : Nat.Prime 1709128369211653937195627140013 :=
  prime_of_cert _ 2 [2, 2, 24251327, 10046995841, 1753650169429] (by decide +kernel) (by simp [p_2, p_24251327, p_10046995841, p_1753650169429])

theorem p_2033869513136742920883476553911 : Nat.Prime 2033869513136742920883476553911 :=
  prime_of_cert _ 7 [2, 5, 269422187, 754900528343177216093] (by decide +kernel) (by simp [p_2, p_5, p_269422187, p_754900528343177216093])

theorem p_5217307614642123606459745379629 : Nat.Prime 5217307614642123606459745379629 :=
  prime_of_cert _ 6 [2, 2, 3, 3, 3, 7, 71, 113, 4013, 6491, 17512639, 1885625713] (by decide +kernel) (by simp [p_2, p_3, p_7, p_71, p_113, p_4013, p_6491, p_17512639, p_1885625713])

theorem p_5813370831312233198112985787783 : Nat.Prime 5813370831312233198112985787783 :=
  prime_of_cert _ 5 [2, 3873281, 750445272536672810223811] (by decide +kernel) (by simp [p_2, p_3873281, p_750445272536672810223811])

theorem p_7058264791208254281173487300227 : Nat.Prime 7058264791208254281173487300227 :=
  prime_of_cert _ 2 [2, 24979, 31849, 23162723, 191517069994561] (by decide +kernel) (by simp [p_2, p_24979, p_31849, p_23162723, p_191517069994561])

theorem p_10155302166736345349882177558093 : Nat.Prime 10155302166736345349882177558093 :=
  prime_of_cert _ 2 [2, 2, 11, 87151, 1135879, 2331501657557932817] (by decide +kernel) (by simp [p_2, p_11, p_87151, p_1135879, p_2331501657557932817])

end OMA.PellPrimes

namespace OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem p_11793698146027562765379091345181 : Nat.Prime 11793698146027562765379091345181 :=
  prime_of_cert _ 2 [2, 2, 5, 7044901, 87244739, 959413599333781] (by decide +kernel) (by simp [p_2, p_5, p_7044901, p_87244739, p_959413599333781])

theorem p_110062555186281812028018187952093 : Nat.Prime 110062555186281812028018187952093 :=
  prime_of_cert _ 2 [2, 2, 7, 53, 733, 1579, 28541, 2245176045367185199] (by decide +kernel) (by simp [p_2, p_7, p_53, p_733, p_1579, p_28541, p_2245176045367185199])

theorem p_183625591740536313648840949259681 : Nat.Prime 183625591740536313648840949259681 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 37, 911, 115123, 48075341, 6151891295773] (by decide +kernel) (by simp [p_2, p_5, p_37, p_911, p_115123, p_48075341, p_6151891295773])

theorem p_190418305763397317833430941135439 : Nat.Prime 190418305763397317833430941135439 :=
  prime_of_cert _ 13 [2, 104566588937, 910512180320436064687] (by decide +kernel) (by simp [p_2, p_104566588937, p_910512180320436064687])

theorem p_241065204040224316855179391726123 : Nat.Prime 241065204040224316855179391726123 :=
  prime_of_cert _ 2 [2, 3, 15991, 261104021, 9622636802757351917] (by decide +kernel) (by simp [p_2, p_3, p_15991, p_261104021, p_9622636802757351917])

theorem p_380836611526794635666861882270879 : Nat.Prime 380836611526794635666861882270879 :=
  prime_of_cert _ 13 [2, 190418305763397317833430941135439] (by decide +kernel) (by simp [p_2, p_190418305763397317833430941135439])

theorem p_2068138113713312424258696717545263 : Nat.Prime 2068138113713312424258696717545263 :=
  prime_of_cert _ 11 [2, 3, 3, 653, 49753867, 4294321783, 823516731223] (by decide +kernel) (by simp [p_2, p_3, p_653, p_49753867, p_4294321783, p_823516731223])

theorem p_3277783283902626337813667084622653 : Nat.Prime 3277783283902626337813667084622653 :=
  prime_of_cert _ 2 [2, 2, 3019, 271429553155235702038230132877] (by decide +kernel) (by simp [p_2, p_3019, p_271429553155235702038230132877])

theorem p_4272187604846526888012875631577117 : Nat.Prime 4272187604846526888012875631577117 :=
  prime_of_cert _ 2 [2, 2, 3, 71, 397, 2869847648243, 4401101374584973] (by decide +kernel) (by simp [p_2, p_3, p_71, p_397, p_2869847648243, p_4401101374584973])

theorem p_5875300445235996723272456836119121 : Nat.Prime 5875300445235996723272456836119121 :=
  prime_of_cert _ 11 [2, 2, 2, 2, 3, 3, 5, 17, 162143, 19398973163, 152606037513157] (by decide +kernel) (by simp [p_2, p_3, p_5, p_17, p_162143, p_19398973163, p_152606037513157])

theorem p_7182085476972086628644152332920053 : Nat.Prime 7182085476972086628644152332920053 :=
  prime_of_cert _ 5 [2, 2, 3, 3, 3, 3, 89, 269, 239920631, 3859185707546497663] (by decide +kernel) (by simp [p_2, p_3, p_89, p_269, p_239920631, p_3859185707546497663])

theorem p_15385882464972845632670947559715839 : Nat.Prime 15385882464972845632670947559715839 :=
  prime_of_cert _ 13 [2, 41, 127, 88491314567, 16695683007292553951] (by decide +kernel) (by simp [p_2, p_41, p_127, p_88491314567, p_16695683007292553951])

theorem p_22670447517349299495799261278791461 : Nat.Prime 22670447517349299495799261278791461 :=
  prime_of_cert _ 14 [2, 2, 3, 5, 7, 937, 246570481, 233630818011939272329] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_937, p_246570481, p_233630818011939272329])

theorem p_43092512861832519771864913997520319 : Nat.Prime 43092512861832519771864913997520319 :=
  prime_of_cert _ 3 [2, 3, 7182085476972086628644152332920053] (by decide +kernel) (by simp [p_2, p_3, p_7182085476972086628644152332920053])

theorem p_44488518176013280007345543592598807 : Nat.Prime 44488518176013280007345543592598807 :=
  prime_of_cert _ 3 [2, 3, 3, 47, 28859, 59617, 102983, 39343583, 7543740383] (by decide +kernel) (by simp [p_2, p_3, p_47, p_28859, p_59617, p_102983, p_39343583, p_7543740383])

theorem p_112022030521426162466668861345638011 : Nat.Prime 112022030521426162466668861345638011 :=
  prime_of_cert _ 6 [2, 5, 7, 261910525153181, 6110158119070241003] (by decide +kernel) (by simp [p_2, p_5, p_7, p_261910525153181, p_6110158119070241003])

theorem p_141642687660425989650382147005365047 : Nat.Prime 141642687660425989650382147005365047 :=
  prime_of_cert _ 5 [2, 3, 3, 43, 111973, 114679, 8220097, 1733720340530771] (by decide +kernel) (by simp [p_2, p_3, p_43, p_111973, p_114679, p_8220097, p_1733720340530771])

theorem p_533341084866337163600102374846617413 : Nat.Prime 533341084866337163600102374846617413 :=
  prime_of_cert _ 2 [2, 2, 457, 2321353, 6180007, 20337552847102635799] (by decide +kernel) (by simp [p_2, p_457, p_2321353, p_6180007, p_20337552847102635799])

theorem p_1951186718881609813487598829274751881 : Nat.Prime 1951186718881609813487598829274751881 :=
  prime_of_cert _ 3 [2, 2, 2, 5, 6911, 7058264791208254281173487300227] (by decide +kernel) (by simp [p_2, p_5, p_6911, p_7058264791208254281173487300227])

theorem p_2593445194596493780020405683801759803 : Nat.Prime 2593445194596493780020405683801759803 :=
  prime_of_cert _ 2 [2, 3, 11, 19, 2068138113713312424258696717545263] (by decide +kernel) (by simp [p_2, p_3, p_11, p_19, p_2068138113713312424258696717545263])

theorem p_4377051458669900156926066700529376787 : Nat.Prime 4377051458669900156926066700529376787 :=
  prime_of_cert _ 2 [2, 269, 1260775367, 6452999950170603001445291] (by decide +kernel) (by simp [p_2, p_269, p_1260775367, p_6452999950170603001445291])

theorem p_69351879590194818844229727235432852769 : Nat.Prime 69351879590194818844229727235432852769 :=
  prime_of_cert _ 3 [2, 2, 2, 2, 2, 75783611, 28597822254650653805374607659] (by decide +kernel) (by simp [p_2, p_75783611, p_28597822254650653805374607659])

theorem p_70981116862900123320706480172289535933 : Nat.Prime 70981116862900123320706480172289535933 :=
  prime_of_cert _ 5 [2, 2, 3, 19, 29, 139, 17299, 309262793657, 14435987922168443] (by decide +kernel) (by simp [p_2, p_3, p_19, p_29, p_139, p_17299, p_309262793657, p_14435987922168443])

theorem p_2856168069369832920370113402858709126199 : Nat.Prime 2856168069369832920370113402858709126199 :=
  prime_of_cert _ 19 [2, 11, 107, 2129, 92761, 16474268959, 372932356854939397] (by decide +kernel) (by simp [p_2, p_11, p_107, p_2129, p_92761, p_16474268959, p_372932356854939397])

theorem p_11373708252791950290453675266610987854117 : Nat.Prime 11373708252791950290453675266610987854117 :=
  prime_of_cert _ 2 [2, 2, 41, 69351879590194818844229727235432852769] (by decide +kernel) (by simp [p_2, p_41, p_69351879590194818844229727235432852769])

theorem p_23095289424662273201684319699065244650699 : Nat.Prime 23095289424662273201684319699065244650699 :=
  prime_of_cert _ 2 [2, 35949894650073888413, 321214980592645562473] (by decide +kernel) (by simp [p_2, p_35949894650073888413, p_321214980592645562473])

theorem p_134151329437703650282743825104190631204859 : Nat.Prime 134151329437703650282743825104190631204859 :=
  prime_of_cert _ 2 [2, 7187, 919019, 10155302166736345349882177558093] (by decide +kernel) (by simp [p_2, p_7187, p_919019, p_10155302166736345349882177558093])

theorem p_151320883654512221024490223342470938566201 : Nat.Prime 151320883654512221024490223342470938566201 :=
  prime_of_cert _ 43 [2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 17, 37, 53, 73, 193, 46817, 7300801, 18971497, 48681161] (by decide +kernel) (by simp [p_2, p_3, p_5, p_7, p_17, p_37, p_53, p_73, p_193, p_46817, p_7300801, p_18971497, p_48681161])

theorem p_1456595226531375348960364254326865489421501 : Nat.Prime 1456595226531375348960364254326865489421501 :=
  prime_of_cert _ 2 [2, 2, 3, 5, 5, 5, 13, 467, 1549, 1468267, 132745511881, 529798943894057] (by decide +kernel) (by simp [p_2, p_3, p_5, p_13, p_467, p_1549, p_1468267, p_132745511881, p_529798943894057])

theorem p_403382329058050816736330601593347883861240363 : Nat.Prime 403382329058050816736330601593347883861240363 :=
  prime_of_cert _ 2 [2, 47, 113, 3220034791, 11793698146027562765379091345181] (by decide +kernel) (by simp [p_2, p_47, p_113, p_3220034791, p_11793698146027562765379091345181])

theorem p_661808953011312171217293513307596141451419452190749972929413319967 : Nat.Prime 661808953011312171217293513307596141451419452190749972929413319967 :=
  prime_of_cert _ 5 [2, 92671, 636992791, 364335814718171977, 15385882464972845632670947559715839] (by decide +kernel) (by simp [p_2, p_92671, p_636992791, p_364335814718171977, p_15385882464972845632670947559715839])

theorem p_17727214615361007818226424047457270244917721446381428774887265188636063 : Nat.Prime 17727214615361007818226424047457270244917721446381428774887265188636063 :=
  prime_of_cert _ 5 [2, 59, 227, 661808953011312171217293513307596141451419452190749972929413319967] (by decide +kernel) (by simp [p_2, p_59, p_227, p_661808953011312171217293513307596141451419452190749972929413319967])

end OMA.PellPrimes

namespace OMA.PellWindow

open Finset

def deficit (n p e b : ℕ) : Prop :=
  0 < n ∧ 2*n < p^b ∧ n.descFactorial 18 % (p^e) = 0 ∧
    ((Ico 1 b).filter fun j => p^j ≤ n % p^j + n % p^j).card < e

instance (n p e b : ℕ) : Decidable (deficit n p e b) := by unfold deficit; infer_instance

/-- A prime-power divisor of the falling factorial exceeds Kummer's carry count. -/
theorem excluded {n p e b : ℕ} (hp : p.Prime) (h : deficit n p e b) :
    ¬ n.descFactorial 18 ∣ n.centralBinom := by
  obtain ⟨hn,hb,hd,hc⟩ := h
  intro hdiv
  have hdvd : p^e ∣ n.centralBinom := (Nat.dvd_of_mod_eq_zero hd).trans hdiv
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp hdvd
  have hlog : Nat.log p (n+n) < b := Nat.log_lt_of_lt_pow (by omega) (by simpa [two_mul] using hb)
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hlog] at hle
  omega

end OMA.PellWindow

namespace OMA.PellWindow
open OMA.PellPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem bad0 : ¬ Nat.descFactorial 28 18 ∣ Nat.centralBinom 28 :=
  excluded (p_2) (e:=17) (b:=6) (by decide +kernel)

private theorem bad1 : ¬ Nat.descFactorial 51 18 ∣ Nat.centralBinom 51 :=
  excluded (p_2) (e:=16) (b:=7) (by decide +kernel)

private theorem bad2 : ¬ Nat.descFactorial 345 18 ∣ Nat.centralBinom 345 :=
  excluded (p_2) (e:=18) (b:=10) (by decide +kernel)

private theorem bad3 : ¬ Nat.descFactorial 378 18 ∣ Nat.centralBinom 378 :=
  excluded (p_2) (e:=16) (b:=10) (by decide +kernel)

private theorem bad4 : ¬ Nat.descFactorial 5253 18 ∣ Nat.centralBinom 5253 :=
  excluded (p_2) (e:=20) (b:=14) (by decide +kernel)

private theorem bad5 : ¬ Nat.descFactorial 16172 18 ∣ Nat.centralBinom 16172 :=
  excluded (p_2) (e:=18) (b:=15) (by decide +kernel)

private theorem bad6 : ¬ Nat.descFactorial 73153 18 ∣ Nat.centralBinom 73153 :=
  excluded (p_2) (e:=21) (b:=18) (by decide +kernel)

private theorem bad7 : ¬ Nat.descFactorial 110840 18 ∣ Nat.centralBinom 110840 :=
  excluded (p_2) (e:=18) (b:=18) (by decide +kernel)

private theorem bad8 : ¬ Nat.descFactorial 1018878 18 ∣ Nat.centralBinom 1018878 :=
  excluded (p_2) (e:=16) (b:=21) (by decide +kernel)

private theorem bad9 : ¬ Nat.descFactorial 5207085 18 ∣ Nat.centralBinom 5207085 :=
  excluded (p_2) (e:=18) (b:=24) (by decide +kernel)

private theorem bad10 : ¬ Nat.descFactorial 14191128 18 ∣ Nat.centralBinom 14191128 :=
  excluded (p_2) (e:=18) (b:=25) (by decide +kernel)

private theorem bad11 : ¬ Nat.descFactorial 35689887 18 ∣ Nat.centralBinom 35689887 :=
  excluded (p_2) (e:=16) (b:=27) (by decide +kernel)

private theorem bad12 : ¬ Nat.descFactorial 197656903 18 ∣ Nat.centralBinom 197656903 :=
  excluded (p_2) (e:=18) (b:=29) (by decide +kernel)

private theorem bad13 : ¬ Nat.descFactorial 1676664950 18 ∣ Nat.centralBinom 1676664950 :=
  excluded (p_41) (e:=1) (b:=6) (by decide +kernel)

private theorem bad14 : ¬ Nat.descFactorial 2753005503 18 ∣ Nat.centralBinom 2753005503 :=
  excluded (p_9887) (e:=1) (b:=3) (by decide +kernel)

private theorem bad15 : ¬ Nat.descFactorial 11492032526 18 ∣ Nat.centralBinom 11492032526 :=
  excluded (p_2) (e:=27) (b:=35) (by decide +kernel)

private theorem bad16 : ¬ Nat.descFactorial 38344420128 18 ∣ Nat.centralBinom 38344420128 :=
  excluded (p_2) (e:=20) (b:=37) (by decide +kernel)

private theorem bad17 : ¬ Nat.descFactorial 534068876278 18 ∣ Nat.centralBinom 534068876278 :=
  excluded (p_107) (e:=1) (b:=6) (by decide +kernel)

private theorem bad18 : ¬ Nat.descFactorial 539880906567 18 ∣ Nat.centralBinom 539880906567 :=
  excluded (p_61) (e:=1) (b:=7) (by decide +kernel)

private theorem bad19 : ¬ Nat.descFactorial 3700398783237 18 ∣ Nat.centralBinom 3700398783237 :=
  excluded (p_379) (e:=1) (b:=5) (by decide +kernel)

private theorem bad20 : ¬ Nat.descFactorial 7438619847753 18 ∣ Nat.centralBinom 7438619847753 :=
  excluded (p_313) (e:=1) (b:=6) (by decide +kernel)

private theorem bad21 : ¬ Nat.descFactorial 103606608992253 18 ∣ Nat.centralBinom 103606608992253 :=
  excluded (p_11) (e:=3) (b:=14) (by decide +kernel)

private theorem bad22 : ¬ Nat.descFactorial 173839975249376 18 ∣ Nat.centralBinom 173839975249376 :=
  excluded (p_71) (e:=1) (b:=8) (by decide +kernel)

private theorem bad23 : ¬ Nat.descFactorial 1191516916169540 18 ∣ Nat.centralBinom 1191516916169540 :=
  excluded (p_769) (e:=1) (b:=6) (by decide +kernel)

private theorem bad24 : ¬ Nat.descFactorial 1443053906043778 18 ∣ Nat.centralBinom 1443053906043778 :=
  excluded (p_3) (e:=10) (b:=33) (by decide +kernel)

private theorem bad25 : ¬ Nat.descFactorial 20099148075620628 18 ∣ Nat.centralBinom 20099148075620628 :=
  excluded (p_6637) (e:=1) (b:=5) (by decide +kernel)

private theorem bad26 : ¬ Nat.descFactorial 55975932149392257 18 ∣ Nat.centralBinom 55975932149392257 :=
  excluded (p_1619837) (e:=1) (b:=3) (by decide +kernel)

private theorem bad27 : ¬ Nat.descFactorial 279945019152645003 18 ∣ Nat.centralBinom 279945019152645003 :=
  excluded (p_11863) (e:=1) (b:=5) (by decide +kernel)

private theorem bad28 : ¬ Nat.descFactorial 383664746607808395 18 ∣ Nat.centralBinom 383664746607808395 :=
  excluded (p_6263) (e:=1) (b:=5) (by decide +kernel)

private theorem bad29 : ¬ Nat.descFactorial 3899131120061409403 18 ∣ Nat.centralBinom 3899131120061409403 :=
  excluded (p_7321) (e:=1) (b:=5) (by decide +kernel)

private theorem bad30 : ¬ Nat.descFactorial 18024076312129057130 18 ∣ Nat.centralBinom 18024076312129057130 :=
  excluded (p_392321) (e:=1) (b:=4) (by decide +kernel)

private theorem bad31 : ¬ Nat.descFactorial 54307890661707086628 18 ∣ Nat.centralBinom 54307890661707086628 :=
  excluded (p_40357) (e:=1) (b:=5) (by decide +kernel)

private theorem bad32 : ¬ Nat.descFactorial 123538856890798133402 18 ∣ Nat.centralBinom 123538856890798133402 :=
  excluded (p_2843) (e:=1) (b:=6) (by decide +kernel)

private theorem bad33 : ¬ Nat.descFactorial 756411338143837803378 18 ∣ Nat.centralBinom 756411338143837803378 :=
  excluded (p_38873) (e:=1) (b:=5) (by decide +kernel)

private theorem bad34 : ¬ Nat.descFactorial 5803696596573407003355 18 ∣ Nat.centralBinom 5803696596573407003355 :=
  excluded (p_103) (e:=1) (b:=11) (by decide +kernel)

private theorem bad35 : ¬ Nat.descFactorial 10535450843352022160653 18 ∣ Nat.centralBinom 10535450843352022160653 :=
  excluded (p_304597) (e:=1) (b:=5) (by decide +kernel)

private theorem bad36 : ¬ Nat.descFactorial 39779128254090391146801 18 ∣ Nat.centralBinom 39779128254090391146801 :=
  excluded (p_1577341) (e:=1) (b:=4) (by decide +kernel)

private theorem bad37 : ¬ Nat.descFactorial 146739900468784472445753 18 ∣ Nat.centralBinom 146739900468784472445753 :=
  excluded (p_7679213) (e:=1) (b:=4) (by decide +kernel)

private theorem bad38 : ¬ Nat.descFactorial 1868772280020324926022932 18 ∣ Nat.centralBinom 1868772280020324926022932 :=
  excluded (p_83656709) (e:=1) (b:=4) (by decide +kernel)

private theorem bad39 : ¬ Nat.descFactorial 2043823155719630592079878 18 ∣ Nat.centralBinom 2043823155719630592079878 :=
  excluded (p_43265273) (e:=1) (b:=4) (by decide +kernel)

private theorem bad40 : ¬ Nat.descFactorial 12808755758960215151136272 18 ∣ Nat.centralBinom 12808755758960215151136272 :=
  excluded (p_89179427) (e:=1) (b:=4) (by decide +kernel)

private theorem bad41 : ¬ Nat.descFactorial 28466784279606043816672528 18 ∣ Nat.centralBinom 28466784279606043816672528 :=
  excluded (p_1542841) (e:=1) (b:=5) (by decide +kernel)

private theorem bad42 : ¬ Nat.descFactorial 396491156758764982841335503 18 ∣ Nat.centralBinom 396491156758764982841335503 :=
  excluded (p_56857) (e:=1) (b:=6) (by decide +kernel)

private theorem bad43 : ¬ Nat.descFactorial 601738870469948052772380501 18 ∣ Nat.centralBinom 601738870469948052772380501 :=
  excluded (p_1867) (e:=1) (b:=9) (by decide +kernel)

private theorem bad44 : ¬ Nat.descFactorial 4124379575256935188274732535 18 ∣ Nat.centralBinom 4124379575256935188274732535 :=
  excluded (p_9901) (e:=1) (b:=7) (by decide +kernel)

private theorem bad45 : ¬ Nat.descFactorial 5522409410343103715962024503 18 ∣ Nat.centralBinom 5522409410343103715962024503 :=
  excluded (p_348688393) (e:=1) (b:=4) (by decide +kernel)

private theorem bad46 : ¬ Nat.descFactorial 76917240588044687040627007528 18 ∣ Nat.centralBinom 76917240588044687040627007528 :=
  excluded (p_3323) (e:=1) (b:=9) (by decide +kernel)

private theorem bad47 : ¬ Nat.descFactorial 193758047519043252667780498142 18 ∣ Nat.centralBinom 193758047519043252667780498142 :=
  excluded (p_88824293) (e:=1) (b:=4) (by decide +kernel)

private theorem bad48 : ¬ Nat.descFactorial 1071318958822282514852816080878 18 ∣ Nat.centralBinom 1071318958822282514852816080878 :=
  excluded (p_190426097753) (e:=1) (b:=3) (by decide +kernel)

private theorem bad49 : ¬ Nat.descFactorial 1328037414476974170409312739750 18 ∣ Nat.centralBinom 1328037414476974170409312739750 :=
  excluded (p_54018521) (e:=1) (b:=4) (by decide +kernel)

private theorem bad50 : ¬ Nat.descFactorial 14921548182923910520898798124753 18 ∣ Nat.centralBinom 14921548182923910520898798124753 :=
  excluded (p_17356741) (e:=1) (b:=5) (by decide +kernel)

private theorem bad51 : ¬ Nat.descFactorial 62389489562261457410972548020975 18 ∣ Nat.centralBinom 62389489562261457410972548020975 :=
  excluded (p_805709999) (e:=1) (b:=4) (by decide +kernel)

private theorem bad52 : ¬ Nat.descFactorial 207830355602112464777730357665653 18 ∣ Nat.centralBinom 207830355602112464777730357665653 :=
  excluded (p_58129) (e:=1) (b:=7) (by decide +kernel)

private theorem bad53 : ¬ Nat.descFactorial 427623923082010425936610427466717 18 ∣ Nat.centralBinom 427623923082010425936610427466717 :=
  excluded (p_96329) (e:=1) (b:=7) (by decide +kernel)

private theorem bad54 : ¬ Nat.descFactorial 2894703430246650596367326209194378 18 ∣ Nat.centralBinom 2894703430246650596367326209194378 :=
  excluded (p_45319) (e:=1) (b:=8) (by decide +kernel)

private theorem bad55 : ¬ Nat.descFactorial 20089221881000670243080492682255560 18 ∣ Nat.centralBinom 20089221881000670243080492682255560 :=
  excluded (p_23669) (e:=1) (b:=8) (by decide +kernel)

private theorem bad56 : ¬ Nat.descFactorial 40318017667850995884364836571055628 18 ∣ Nat.centralBinom 40318017667850995884364836571055628 :=
  excluded (p_2384971469) (e:=1) (b:=4) (by decide +kernel)

private theorem bad57 : ¬ Nat.descFactorial 137693575194992880177418148331542876 18 ∣ Nat.centralBinom 137693575194992880177418148331542876 :=
  excluded (p_58889) (e:=1) (b:=8) (by decide +kernel)

private theorem bad58 : ¬ Nat.descFactorial 561557543919667291784740385785584403 18 ∣ Nat.centralBinom 561557543919667291784740385785584403 :=
  excluded (p_20173409) (e:=1) (b:=5) (by decide +kernel)

private theorem bad59 : ¬ Nat.descFactorial 6468667056192653556814507671138269097 18 ∣ Nat.centralBinom 6468667056192653556814507671138269097 :=
  excluded (p_216844409447) (e:=1) (b:=4) (by decide +kernel)

private theorem bad60 : ¬ Nat.descFactorial 7821487597207491089102000564427126003 18 ∣ Nat.centralBinom 7821487597207491089102000564427126003 :=
  excluded (p_82479128846683) (e:=1) (b:=3) (by decide +kernel)

private theorem bad61 : ¬ Nat.descFactorial 44336903588864625406702707152329339107 18 ∣ Nat.centralBinom 44336903588864625406702707152329339107 :=
  excluded (p_10613130748447) (e:=1) (b:=3) (by decide +kernel)

private theorem bad62 : ¬ Nat.descFactorial 108939268816985207955643267516194179628 18 ∣ Nat.centralBinom 108939268816985207955643267516194179628 :=
  excluded (p_319987627141339) (e:=1) (b:=3) (by decide +kernel)

private theorem bad63 : ¬ Nat.descFactorial 1517328275840585420289903744662291388778 18 ∣ Nat.centralBinom 1517328275840585420289903744662291388778 :=
  excluded (p_753401351957) (e:=1) (b:=4) (by decide +kernel)

private theorem bad64 : ¬ Nat.descFactorial 2082890702872153444624028389613840393426 18 ∣ Nat.centralBinom 2082890702872153444624028389613840393426 :=
  excluded (p_27752867841511) (e:=1) (b:=3) (by decide +kernel)

private theorem bad65 : ¬ Nat.descFactorial 14276345262039214388078094284901715649330 18 ∣ Nat.centralBinom 14276345262039214388078094284901715649330 :=
  excluded (p_599786069) (e:=1) (b:=5) (by decide +kernel)

private theorem bad66 : ¬ Nat.descFactorial 21133656592951210676103009157755885263253 18 ∣ Nat.centralBinom 21133656592951210676103009157755885263253 :=
  excluded (p_60937780171627) (e:=1) (b:=3) (by decide +kernel)

private theorem bad67 : ¬ Nat.descFactorial 294353864025476364045152224463920102296753 18 ∣ Nat.centralBinom 294353864025476364045152224463920102296753 :=
  excluded (p_119505104158771) (e:=1) (b:=3) (by decide +kernel)

private theorem bad68 : ¬ Nat.descFactorial 670684337657777216515380326947985468413827 18 ∣ Nat.centralBinom 670684337657777216515380326947985468413827 :=
  excluded (p_98308193563) (e:=1) (b:=4) (by decide +kernel)

private theorem bad69 : ¬ Nat.descFactorial 4099820439763717885956028133337125546891278 18 ∣ Nat.centralBinom 4099820439763717885956028133337125546891278 :=
  excluded (p_6425872274027) (e:=1) (b:=4) (by decide +kernel)

private theorem bad70 : ¬ Nat.descFactorial 4596938837473038168335739657031200109744905 18 ∣ Nat.centralBinom 4596938837473038168335739657031200109744905 :=
  excluded (p_48661773238120327) (e:=1) (b:=3) (by decide +kernel)

private theorem bad71 : ¬ Nat.descFactorial 57103132292666574039339241642255837554181128 18 ∣ Nat.centralBinom 57103132292666574039339241642255837554181128 :=
  excluded (p_1804953284200309) (e:=1) (b:=3) (by decide +kernel)

private theorem bad72 : ¬ Nat.descFactorial 215958273835101391564507841248861706988858620 18 ∣ Nat.centralBinom 215958273835101391564507841248861706988858620 :=
  excluded (p_4180464921714757177) (e:=1) (b:=3) (by decide +kernel)

private theorem bad73 : ¬ Nat.descFactorial 795344031657568318664793354858244600211644503 18 ∣ Nat.centralBinom 795344031657568318664793354858244600211644503 :=
  excluded (p_6580844350862303) (e:=1) (b:=3) (by decide +kernel)

private theorem bad74 : ¬ Nat.descFactorial 1480200029321056250989720091469761533622209832 18 ∣ Nat.centralBinom 1480200029321056250989720091469761533622209832 :=
  excluded (p_1557458973504929191) (e:=1) (b:=3) (by decide +kernel)

private theorem bad75 : ¬ Nat.descFactorial 11077713310913289887267767726373168565408841903 18 ∣ Nat.centralBinom 11077713310913289887267767726373168565408841903 :=
  excluded (p_2610784387) (e:=1) (b:=5) (by decide +kernel)

private theorem bad76 : ¬ Nat.descFactorial 69537893490564990306555009501806521664944061565 18 ∣ Nat.centralBinom 69537893490564990306555009501806521664944061565 :=
  excluded (p_10745088481) (e:=1) (b:=5) (by decide +kernel)

private theorem bad77 : ¬ Nat.descFactorial 154292642321128490103083954814366115315512142128 18 ∣ Nat.centralBinom 154292642321128490103083954814366115315512142128 :=
  excluded (p_161355370214315999471) (e:=1) (b:=3) (by decide +kernel)

private theorem bad78 : ¬ Nat.descFactorial 476619812502542639780521533713606182626241820751 18 ∣ Nat.centralBinom 476619812502542639780521533713606182626241820751 :=
  excluded (p_383759063780657) (e:=1) (b:=4) (by decide +kernel)

private theorem bad79 : ¬ Nat.descFactorial 2149019279184885571555907599674752445851761147878 18 ∣ Nat.centralBinom 2149019279184885571555907599674752445851761147878 :=
  excluded (p_2323227108979691) (e:=1) (b:=4) (by decide +kernel)

private theorem bad80 : ¬ Nat.descFactorial 22390985745688091777319148551740451114404998965062 18 ∣ Nat.centralBinom 22390985745688091777319148551740451114404998965062 :=
  excluded (p_1336058354595820969) (e:=1) (b:=3) (by decide +kernel)

private theorem bad81 : ¬ Nat.descFactorial 29931977266267269511679622440632168126609143928153 18 ∣ Nat.centralBinom 29931977266267269511679622440632168126609143928153 :=
  excluded (p_4330758124853822807) (e:=1) (b:=3) (by decide +kernel)

private theorem bad82 : ¬ Nat.descFactorial 153470099425789408953076944135689721044116244071742 18 ∣ Nat.centralBinom 153470099425789408953076944135689721044116244071742 :=
  excluded (p_5600748293801) (e:=1) (b:=4) (by decide +kernel)

private theorem bad83 : ¬ Nat.descFactorial 416898662448556887591958806569175601326676253846253 18 ∣ Nat.centralBinom 416898662448556887591958806569175601326676253846253 :=
  excluded (p_16932627171761495329) (e:=1) (b:=3) (by decide +kernel)

private theorem bad84 : ¬ Nat.descFactorial 5806649297013529156775743669527826250446858409919378 18 ∣ Nat.centralBinom 5806649297013529156775743669527826250446858409919378 :=
  excluded (p_2516639397290092253449) (e:=1) (b:=3) (by decide +kernel)

private theorem bad85 : ¬ Nat.descFactorial 7209827872218074987306459278650923452316744722688151 18 ∣ Nat.centralBinom 7209827872218074987306459278650923452316744722688151 :=
  excluded (p_21301621327040617001) (e:=1) (b:=3) (by decide +kernel)

private theorem bad86 : ¬ Nat.descFactorial 49416895395291687140250995490158376570022804349279925 18 ∣ Nat.centralBinom 49416895395291687140250995490158376570022804349279925 :=
  excluded (p_5759824801) (e:=1) (b:=6) (by decide +kernel)

private theorem bad87 : ¬ Nat.descFactorial 80876191495740851307268452566820391904929341485025028 18 ∣ Nat.centralBinom 80876191495740851307268452566820391904929341485025028 :=
  excluded (p_48841170941293747) (e:=1) (b:=4) (by decide +kernel)

private theorem bad88 : ¬ Nat.descFactorial 1126460031643358389144982592265957660418563922380431003 18 ∣ Nat.centralBinom 1126460031643358389144982592265957660418563922380431003 :=
  excluded (p_2350089017) (e:=1) (b:=6) (by decide +kernel)

private theorem bad89 : ¬ Nat.descFactorial 2321542183868474457820902568577045611194877395706619312 18 ∣ Nat.centralBinom 2321542183868474457820902568577045611194877395706619312 :=
  excluded (p_498533759) (e:=1) (b:=7) (by decide +kernel)

private theorem bad90 : ¬ Nat.descFactorial 15689564251511276596722487839156586853954965571841009003 18 ∣ Nat.centralBinom 15689564251511276596722487839156586853954965571841009003 :=
  excluded (p_325927017030014354601169) (e:=1) (b:=3) (by decide +kernel)

private theorem bad91 : ¬ Nat.descFactorial 15912086847184497469751867470886861565826298884224063860 18 ∣ Nat.centralBinom 15912086847184497469751867470886861565826298884224063860 :=
  excluded (p_41153014758668223325561) (e:=1) (b:=3) (by decide +kernel)

private theorem bad92 : ¬ Nat.descFactorial 218527439489514513964969847155926258294950954083393695028 18 ∣ Nat.centralBinom 218527439489514513964969847155926258294950954083393695028 :=
  excluded (p_2228660604134101) (e:=1) (b:=4) (by decide +kernel)

private theorem bad93 : ¬ Nat.descFactorial 747529373377776557343343320622530035881298204672808730065 18 ∣ Nat.centralBinom 747529373377776557343343320622530035881298204672808730065 :=
  excluded (p_16985770271670874537403) (e:=1) (b:=3) (by decide +kernel)

private theorem bad94 : ¬ Nat.descFactorial 3043694588601691918912855372343811029275358391595670721378 18 ∣ Nat.centralBinom 3043694588601691918912855372343811029275358391595670721378 :=
  excluded (p_6707091322347963109) (e:=1) (b:=4) (by decide +kernel)

private theorem bad95 : ¬ Nat.descFactorial 5123642547898012893572961074630079265819498217915799282747 18 ∣ Nat.centralBinom 5123642547898012893572961074630079265819498217915799282747 :=
  excluded (p_55502866213423352006219597) (e:=1) (b:=3) (by decide +kernel)

private theorem bad96 : ¬ Nat.descFactorial 42393196800934172350815005365657428151560066528255996404253 18 ∣ Nat.centralBinom 42393196800934172350815005365657428151560066528255996404253 :=
  excluded (p_79276077416961935750392111) (e:=1) (b:=3) (by decide +kernel)

private theorem bad97 : ¬ Nat.descFactorial 240702136685460182990098728337886094508166827027248704461370 18 ∣ Nat.centralBinom 240702136685460182990098728337886094508166827027248704461370 :=
  excluded (p_346094824056311852840119) (e:=1) (b:=3) (by decide +kernel)

private theorem bad98 : ¬ Nat.descFactorial 590461060624476720992497219746860183092565573003988278938153 18 ∣ Nat.centralBinom 590461060624476720992497219746860183092565573003988278938153 :=
  excluded (p_87110664205189) (e:=1) (b:=5) (by decide +kernel)

private theorem bad99 : ¬ Nat.descFactorial 1649796988336312967233023714163414636732312599870003144980426 18 ∣ Nat.centralBinom 1649796988336312967233023714163414636732312599870003144980426 :=
  excluded (p_349581441614408884717779775057) (e:=1) (b:=3) (by decide +kernel)

private theorem bad100 : ¬ Nat.descFactorial 8224061651941739921544146071090385135144357955527579908729878 18 ∣ Nat.centralBinom 8224061651941739921544146071090385135144357955527579908729878 :=
  excluded (p_25933919083) (e:=1) (b:=6) (by decide +kernel)

private theorem bad101 : ¬ Nat.descFactorial 77505340483344801146254447181478699901593837004569410027830827 18 ∣ Nat.centralBinom 77505340483344801146254447181478699901593837004569410027830827 :=
  excluded (p_12713596002720275236507) (e:=1) (b:=3) (by decide +kernel)

private theorem bad102 : ¬ Nat.descFactorial 114546402066559882180625547775518531708928445804382130443280128 18 ∣ Nat.centralBinom 114546402066559882180625547775518531708928445804382130443280128 :=
  excluded (p_420563865840707323684129) (e:=1) (b:=3) (by decide +kernel)

private theorem bad103 : ¬ Nat.descFactorial 531229506601744877436140062999544882948538837659923096884414177 18 ∣ Nat.centralBinom 531229506601744877436140062999544882948538837659923096884414177 :=
  excluded (p_21546356970887502354694417) (e:=1) (b:=3) (by decide +kernel)

private theorem bad104 : ¬ Nat.descFactorial 1595425567279896610607213522786169058789853883305822246297191903 18 ∣ Nat.centralBinom 1595425567279896610607213522786169058789853883305822246297191903 :=
  excluded (p_5026319600495873107927333) (e:=1) (b:=3) (by decide +kernel)

private theorem bad105 : ¬ Nat.descFactorial 22221411539851992666320363771230848291349025920477129317717406503 18 ∣ Nat.centralBinom 22221411539851992666320363771230848291349025920477129317717406503 :=
  excluded (p_2572102501631210156925283879) (e:=1) (b:=3) (by decide +kernel)

private theorem bad106 : ¬ Nat.descFactorial 24956478933500340508910941893707803482218707348644322780257064676 18 ∣ Nat.centralBinom 24956478933500340508910941893707803482218707348644322780257064676 :=
  excluded (p_1148252448208658339263248189149) (e:=1) (b:=3) (by decide +kernel)

private theorem bad107 : ¬ Nat.descFactorial 171054251328773514221469867262139288894792773413895367193636384320 18 ∣ Nat.centralBinom 171054251328773514221469867262139288894792773413895367193636384320 :=
  excluded (p_4354639489530572748170907607) (e:=1) (b:=3) (by decide +kernel)

private theorem bad108 : ¬ Nat.descFactorial 309504335990648000717877879274445707020096509003373988201746499128 18 ∣ Nat.centralBinom 309504335990648000717877879274445707020096509003373988201746499128 :=
  excluded (p_42893517484110064632747571) (e:=1) (b:=3) (by decide +kernel)

private theorem bad109 : ¬ Nat.descFactorial 4310839292329220017383969946071009049990002100126758705506733581278 18 ∣ Nat.centralBinom 4310839292329220017383969946071009049990002100126758705506733581278 :=
  excluded (p_1062690453830337638939999) (e:=1) (b:=3) (by decide +kernel)

private theorem bad110 : ¬ Nat.descFactorial 8035908711246626299068177035326731242574522172426467365832746994597 18 ∣ Nat.centralBinom 8035908711246626299068177035326731242574522172426467365832746994597 :=
  excluded (p_51796980641099666612852095591) (e:=1) (b:=3) (by decide +kernel)

private theorem bad111 : ¬ Nat.descFactorial 55078937698358469834435861118345851479240324500436648313254031336615 18 ∣ Nat.centralBinom 55078937698358469834435861118345851479240324500436648313254031336615 :=
  excluded (p_183625591740536313648840949259681) (e:=1) (b:=3) (by decide +kernel)

private theorem bad112 : ¬ Nat.descFactorial 60042245756618432242657701365719680992839932892771247888892523638753 18 ∣ Nat.centralBinom 60042245756618432242657701365719680992839932892771247888892523638753 :=
  excluded (p_36066905042540164301377249) (e:=1) (b:=3) (by decide +kernel)

private theorem bad113 : ¬ Nat.descFactorial 836280601300328831379823849174004524849769058398670711738988597361253 18 ∣ Nat.centralBinom 836280601300328831379823849174004524849769058398670711738988597361253 :=
  excluded (p_380836611526794635666861882270879) (e:=1) (b:=3) (by decide +kernel)

private theorem bad114 : ¬ Nat.descFactorial 2587537648542480167959444094433313752305513920813973847475364275195310 18 ∣ Nat.centralBinom 2587537648542480167959444094433313752305513920813973847475364275195310 :=
  excluded (p_5217307614642123606459745379629) (e:=1) (b:=3) (by decide +kernel)

private theorem bad115 : ¬ Nat.descFactorial 11647886172447985207074876187070343666903926884688618716456947839418778 18 ∣ Nat.centralBinom 11647886172447985207074876187070343666903926884688618716456947839418778 :=
  excluded (p_1164908893837385464219247220137) (e:=1) (b:=3) (by decide +kernel)

private theorem bad116 : ¬ Nat.descFactorial 17735246884620098513174125810240102037026489696367186861500604454005462 18 ∣ Nat.centralBinom 17735246884620098513174125810240102037026489696367186861500604454005462 :=
  excluded (p_7399486816617047305160311) (e:=1) (b:=3) (by decide +kernel)

private theorem bad117 : ¬ Nat.descFactorial 162234125812971464067668442769810806811805207327241991318658281154501628 18 ∣ Nat.centralBinom 162234125812971464067668442769810806811805207327241991318658281154501628 :=
  excluded (p_3277783283902626337813667084622653) (e:=1) (b:=3) (by decide +kernel)

private theorem bad118 : ¬ Nat.descFactorial 833179086921967367456641930230491701511132907979927152419701463865894975 18 ∣ Nat.centralBinom 833179086921967367456641930230491701511132907979927152419701463865894975 :=
  excluded (p_17727214615361007818226424047457270244917721446381428774887265188636063) (e:=1) (b:=2) (by decide +kernel)

private theorem bad119 : ¬ Nat.descFactorial 2259629875209152511740283322590280951698368975696699259744758988323604003 18 ∣ Nat.centralBinom 2259629875209152511740283322590280951698368975696699259744758988323604003 :=
  excluded (p_61161476453575706271321212159) (e:=1) (b:=3) (by decide +kernel)

private theorem bad120 : ¬ Nat.descFactorial 5710694417909973362772234075036194510071050441905733732754881380158421901 18 ∣ Nat.centralBinom 5710694417909973362772234075036194510071050441905733732754881380158421901 :=
  excluded (p_1951186718881609813487598829274751881) (e:=1) (b:=3) (by decide +kernel)

private theorem bad121 : ¬ Nat.descFactorial 31472584127115163700296298073494122516965360452426547645107967555375954403 18 ∣ Nat.centralBinom 31472584127115163700296298073494122516965360452426547645107967555375954403 :=
  excluded (p_99189286942363930572797059) (e:=1) (b:=3) (by decide +kernel)

private theorem bad122 : ¬ Nat.descFactorial 268281078451224949840870742090123894572832490855615729105296396000542986392 18 ∣ Nat.centralBinom 268281078451224949840870742090123894572832490855615729105296396000542986392 :=
  excluded (p_1709128369211653937195627140013) (e:=1) (b:=3) (by decide +kernel)

private theorem bad123 : ¬ Nat.descFactorial 438356547904403139292407889706327434285816677358274967771766786786939757628 18 ∣ Nat.centralBinom 438356547904403139292407889706327434285816677358274967771766786786939757628 :=
  excluded (p_37623704782842684259858354631) (e:=1) (b:=3) (by decide +kernel)

private theorem bad124 : ¬ Nat.descFactorial 1838825867320126802714146198035844392140841215803949894760210303806557846412 18 ∣ Nat.centralBinom 1838825867320126802714146198035844392140841215803949894760210303806557846412 :=
  excluded (p_2033869513136742920883476553911) (e:=1) (b:=3) (by decide +kernel)

private theorem bad125 : ¬ Nat.descFactorial 6105519086534528786393414157815089957484468122563423001159627047461780652378 18 ∣ Nat.centralBinom 6105519086534528786393414157815089957484468122563423001159627047461780652378 :=
  excluded (p_241065204040224316855179391726123) (e:=1) (b:=3) (by decide +kernel)

private theorem bad126 : ¬ Nat.descFactorial 85038910663578999870215390319704931970496737038529647048463011877677989375653 18 ∣ Nat.centralBinom 85038910663578999870215390319704931970496737038529647048463011877677989375653 :=
  excluded (p_223747335069681058299207411737) (e:=1) (b:=3) (by decide +kernel)

private theorem bad127 : ¬ Nat.descFactorial 86385674082207511881392922311089663560750550922600284844753019810710975723001 18 ∣ Nat.centralBinom 86385674082207511881392922311089663560750550922600284844753019810710975723001 :=
  excluded (p_933959057443321466849084076043) (e:=1) (b:=3) (by decide +kernel)

private theorem bad128 : ¬ Nat.descFactorial 592096218582662920500592303533466858074840800438429960379054962944331468122515 18 ∣ Nat.centralBinom 592096218582662920500592303533466858074840800438429960379054962944331468122515 :=
  excluded (p_110062555186281812028018187952093) (e:=1) (b:=3) (by decide +kernel)

private theorem bad129 : ¬ Nat.descFactorial 1184439230203571469396622050318053957629469850416851635677322539240030070606753 18 ∣ Nat.centralBinom 1184439230203571469396622050318053957629469850416851635677322539240030070606753 :=
  excluded (p_5813370831312233198112985787783) (e:=1) (b:=3) (by decide +kernel)

private theorem bad130 : ¬ Nat.descFactorial 16497110312186421571682493314133050474842081168797393252434052537482742999118878 18 ∣ Nat.centralBinom 16497110312186421571682493314133050474842081168797393252434052537482742999118878 :=
  excluded (p_43092512861832519771864913997520319) (e:=1) (b:=3) (by decide +kernel)

private theorem bad131 : ¬ Nat.descFactorial 27815918773392367600858680113428781542667104564586436104281367082652933639819682 18 ∣ Nat.centralBinom 27815918773392367600858680113428781542667104564586436104281367082652933639819682 :=
  excluded (p_141642687660425989650382147005365047) (e:=1) (b:=3) (by decide +kernel)

private theorem bad132 : ¬ Nat.descFactorial 190653143557750140274388007591578292455706596899958643292160937857770926177603170 18 ∣ Nat.centralBinom 190653143557750140274388007591578292455706596899958643292160937857770926177603170 :=
  excluded (p_4272187604846526888012875631577117) (e:=1) (b:=3) (by decide +kernel)

private theorem bad133 : ¬ Nat.descFactorial 229775105140406330534158284347544652690159666512746653898399412985518371917057528 18 ∣ Nat.centralBinom 229775105140406330534158284347544652690159666512746653898399412985518371917057528 :=
  excluded (p_2856168069369832920370113402858709126199) (e:=1) (b:=3) (by decide +kernel)

private theorem bad134 : ¬ Nat.descFactorial 3200354361653502205906533487551492087187393250009655761325157729259774463839686503 18 ∣ Nat.centralBinom 3200354361653502205906533487551492087187393250009655761325157729259774463839686503 :=
  excluded (p_23095289424662273201684319699065244650699) (e:=1) (b:=3) (by decide +kernel)

private theorem bad135 : ¬ Nat.descFactorial 8956639459358260159964613603601756567075246919245909825293755447594433921046214355 18 ∣ Nat.centralBinom 8956639459358260159964613603601756567075246919245909825293755447594433921046214355 :=
  excluded (p_22670447517349299495799261278791461) (e:=1) (b:=3) (by decide +kernel)

private theorem bad136 : ¬ Nat.descFactorial 44575185958008624552157310541373344567933345833622434004653808796651324121838553503 18 ∣ Nat.centralBinom 44575185958008624552157310541373344567933345833622434004653808796651324121838553503 :=
  excluded (p_112022030521426162466668861345638011) (e:=1) (b:=3) (by decide +kernel)

private theorem bad137 : ¬ Nat.descFactorial 61389720129376962505432437852184676703879449360986244710115442935239293897720097977 18 ∣ Nat.centralBinom 61389720129376962505432437852184676703879449360986244710115442935239293897720097977 :=
  excluded (p_4377051458669900156926066700529376787) (e:=1) (b:=3) (by decide +kernel)

private theorem bad138 : ¬ Nat.descFactorial 620852249050467241524295814091675331863879448420704420303828165423858763241900062528 18 ∣ Nat.centralBinom 620852249050467241524295814091675331863879448420704420303828165423858763241900062528 :=
  excluded (p_5875300445235996723272456836119121) (e:=1) (b:=3) (by decide +kernel)

private theorem bad139 : ¬ Nat.descFactorial 2884010089994586379141004721679652185816686840892618377308484972758325069643241202380 18 ∣ Nat.centralBinom 2884010089994586379141004721679652185816686840892618377308484972758325069643241202380 :=
  excluded (p_201062946718741) (e:=1) (b:=6) (by decide +kernel)

private theorem bad140 : ¬ Nat.descFactorial 8647356300748532756787984086742081301526378932056239450248940507137371361264762321878 18 ∣ Nat.centralBinom 8647356300748532756787984086742081301526378932056239450248940507137371361264762321878 :=
  excluded (p_134151329437703650282743825104190631204859) (e:=1) (b:=3) (by decide +kernel)

private theorem bad141 : ¬ Nat.descFactorial 19767299228515824176608970600395874320356726987640670838013880464209194864139693945176 18 ∣ Nat.centralBinom 19767299228515824176608970600395874320356726987640670838013880464209194864139693945176 :=
  excluded (p_2593445194596493780020405683801759803) (e:=1) (b:=3) (by decide +kernel)

private theorem bad142 : ¬ Nat.descFactorial 120442135961428991353507481400297462889505425600366647883181338934499340294464772443753 18 ∣ Nat.centralBinom 120442135961428991353507481400297462889505425600366647883181338934499340294464772443753 :=
  excluded (p_44488518176013280007345543592598807) (e:=1) (b:=3) (by decide +kernel)

private theorem bad143 : ¬ Nat.descFactorial 928642292338797455823243555767244402076406087520503871583506867472733077991202620951757 18 ∣ Nat.centralBinom 928642292338797455823243555767244402076406087520503871583506867472733077991202620951757 :=
  excluded (p_70981116862900123320706480172289535933) (e:=1) (b:=3) (by decide +kernel)

private theorem bad144 : ¬ Nat.descFactorial 1677542547159257346192316755517422399151549579473076830914289804575853392761242051890653 18 ∣ Nat.centralBinom 1677542547159257346192316755517422399151549579473076830914289804575853392761242051890653 :=
  excluded (p_151320883654512221024490223342470938566201) (e:=1) (b:=3) (by decide +kernel)

private theorem bad145 : ¬ Nat.descFactorial 6365008961861966007905583100889619346478162210570935023595759394032425506959083730248447 18 ∣ Nat.centralBinom 6365008961861966007905583100889619346478162210570935023595759394032425506959083730248447 :=
  excluded (p_1456595226531375348960364254326865489421501) (e:=1) (b:=3) (by decide +kernel)

private theorem bad146 : ¬ Nat.descFactorial 23365153524268173855338927095843616125232188687022708984916875925127448158362923954025378 18 ∣ Nat.centralBinom 23365153524268173855338927095843616125232188687022708984916875925127448158362923954025378 :=
  excluded (p_533341084866337163600102374846617413) (e:=1) (b:=3) (by decide +kernel)

private theorem bad147 : ¬ Nat.descFactorial 299019934123002786188705283952331017816416943494761354031511902841247292788097600705263126 18 ∣ Nat.centralBinom 299019934123002786188705283952331017816416943494761354031511902841247292788097600705263126 :=
  excluded (p_11373708252791950290453675266610987854117) (e:=1) (b:=3) (by decide +kernel)

private theorem bad148 : ¬ Nat.descFactorial 325434606792595176628552662586293203354099092038844848957921973147208420824319693304464628 18 ∣ Nat.centralBinom 325434606792595176628552662586293203354099092038844848957921973147208420824319693304464628 :=
  excluded (p_403382329058050816736330601593347883861240363) (e:=1) (b:=3) (by decide +kernel)

def rejected : List ℕ := [
  28,
  51,
  345,
  378,
  5253,
  16172,
  73153,
  110840,
  1018878,
  5207085,
  14191128,
  35689887,
  197656903,
  1676664950,
  2753005503,
  11492032526,
  38344420128,
  534068876278,
  539880906567,
  3700398783237,
  7438619847753,
  103606608992253,
  173839975249376,
  1191516916169540,
  1443053906043778,
  20099148075620628,
  55975932149392257,
  279945019152645003,
  383664746607808395,
  3899131120061409403,
  18024076312129057130,
  54307890661707086628,
  123538856890798133402,
  756411338143837803378,
  5803696596573407003355,
  10535450843352022160653,
  39779128254090391146801,
  146739900468784472445753,
  1868772280020324926022932,
  2043823155719630592079878,
  12808755758960215151136272,
  28466784279606043816672528,
  396491156758764982841335503,
  601738870469948052772380501,
  4124379575256935188274732535,
  5522409410343103715962024503,
  76917240588044687040627007528,
  193758047519043252667780498142,
  1071318958822282514852816080878,
  1328037414476974170409312739750,
  14921548182923910520898798124753,
  62389489562261457410972548020975,
  207830355602112464777730357665653,
  427623923082010425936610427466717,
  2894703430246650596367326209194378,
  20089221881000670243080492682255560,
  40318017667850995884364836571055628,
  137693575194992880177418148331542876,
  561557543919667291784740385785584403,
  6468667056192653556814507671138269097,
  7821487597207491089102000564427126003,
  44336903588864625406702707152329339107,
  108939268816985207955643267516194179628,
  1517328275840585420289903744662291388778,
  2082890702872153444624028389613840393426,
  14276345262039214388078094284901715649330,
  21133656592951210676103009157755885263253,
  294353864025476364045152224463920102296753,
  670684337657777216515380326947985468413827,
  4099820439763717885956028133337125546891278,
  4596938837473038168335739657031200109744905,
  57103132292666574039339241642255837554181128,
  215958273835101391564507841248861706988858620,
  795344031657568318664793354858244600211644503,
  1480200029321056250989720091469761533622209832,
  11077713310913289887267767726373168565408841903,
  69537893490564990306555009501806521664944061565,
  154292642321128490103083954814366115315512142128,
  476619812502542639780521533713606182626241820751,
  2149019279184885571555907599674752445851761147878,
  22390985745688091777319148551740451114404998965062,
  29931977266267269511679622440632168126609143928153,
  153470099425789408953076944135689721044116244071742,
  416898662448556887591958806569175601326676253846253,
  5806649297013529156775743669527826250446858409919378,
  7209827872218074987306459278650923452316744722688151,
  49416895395291687140250995490158376570022804349279925,
  80876191495740851307268452566820391904929341485025028,
  1126460031643358389144982592265957660418563922380431003,
  2321542183868474457820902568577045611194877395706619312,
  15689564251511276596722487839156586853954965571841009003,
  15912086847184497469751867470886861565826298884224063860,
  218527439489514513964969847155926258294950954083393695028,
  747529373377776557343343320622530035881298204672808730065,
  3043694588601691918912855372343811029275358391595670721378,
  5123642547898012893572961074630079265819498217915799282747,
  42393196800934172350815005365657428151560066528255996404253,
  240702136685460182990098728337886094508166827027248704461370,
  590461060624476720992497219746860183092565573003988278938153,
  1649796988336312967233023714163414636732312599870003144980426,
  8224061651941739921544146071090385135144357955527579908729878,
  77505340483344801146254447181478699901593837004569410027830827,
  114546402066559882180625547775518531708928445804382130443280128,
  531229506601744877436140062999544882948538837659923096884414177,
  1595425567279896610607213522786169058789853883305822246297191903,
  22221411539851992666320363771230848291349025920477129317717406503,
  24956478933500340508910941893707803482218707348644322780257064676,
  171054251328773514221469867262139288894792773413895367193636384320,
  309504335990648000717877879274445707020096509003373988201746499128,
  4310839292329220017383969946071009049990002100126758705506733581278,
  8035908711246626299068177035326731242574522172426467365832746994597,
  55078937698358469834435861118345851479240324500436648313254031336615,
  60042245756618432242657701365719680992839932892771247888892523638753,
  836280601300328831379823849174004524849769058398670711738988597361253,
  2587537648542480167959444094433313752305513920813973847475364275195310,
  11647886172447985207074876187070343666903926884688618716456947839418778,
  17735246884620098513174125810240102037026489696367186861500604454005462,
  162234125812971464067668442769810806811805207327241991318658281154501628,
  833179086921967367456641930230491701511132907979927152419701463865894975,
  2259629875209152511740283322590280951698368975696699259744758988323604003,
  5710694417909973362772234075036194510071050441905733732754881380158421901,
  31472584127115163700296298073494122516965360452426547645107967555375954403,
  268281078451224949840870742090123894572832490855615729105296396000542986392,
  438356547904403139292407889706327434285816677358274967771766786786939757628,
  1838825867320126802714146198035844392140841215803949894760210303806557846412,
  6105519086534528786393414157815089957484468122563423001159627047461780652378,
  85038910663578999870215390319704931970496737038529647048463011877677989375653,
  86385674082207511881392922311089663560750550922600284844753019810710975723001,
  592096218582662920500592303533466858074840800438429960379054962944331468122515,
  1184439230203571469396622050318053957629469850416851635677322539240030070606753,
  16497110312186421571682493314133050474842081168797393252434052537482742999118878,
  27815918773392367600858680113428781542667104564586436104281367082652933639819682,
  190653143557750140274388007591578292455706596899958643292160937857770926177603170,
  229775105140406330534158284347544652690159666512746653898399412985518371917057528,
  3200354361653502205906533487551492087187393250009655761325157729259774463839686503,
  8956639459358260159964613603601756567075246919245909825293755447594433921046214355,
  44575185958008624552157310541373344567933345833622434004653808796651324121838553503,
  61389720129376962505432437852184676703879449360986244710115442935239293897720097977,
  620852249050467241524295814091675331863879448420704420303828165423858763241900062528,
  2884010089994586379141004721679652185816686840892618377308484972758325069643241202380,
  8647356300748532756787984086742081301526378932056239450248940507137371361264762321878,
  19767299228515824176608970600395874320356726987640670838013880464209194864139693945176,
  120442135961428991353507481400297462889505425600366647883181338934499340294464772443753,
  928642292338797455823243555767244402076406087520503871583506867472733077991202620951757,
  1677542547159257346192316755517422399151549579473076830914289804575853392761242051890653,
  6365008961861966007905583100889619346478162210570935023595759394032425506959083730248447,
  23365153524268173855338927095843616125232188687022708984916875925127448158362923954025378,
  299019934123002786188705283952331017816416943494761354031511902841247292788097600705263126,
  325434606792595176628552662586293203354099092038844848957921973147208420824319693304464628]

theorem rejected_bad : ∀ n ∈ rejected, ¬ n.descFactorial 18 ∣ n.centralBinom := by
  simp only [rejected, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, not_false_eq_true, and_true, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16, bad17, bad18, bad19, bad20, bad21, bad22, bad23, bad24, bad25, bad26, bad27, bad28, bad29, bad30, bad31, bad32, bad33, bad34, bad35, bad36, bad37, bad38, bad39, bad40, bad41, bad42, bad43, bad44, bad45, bad46, bad47, bad48, bad49, bad50, bad51, bad52, bad53, bad54, bad55, bad56, bad57, bad58, bad59, bad60, bad61, bad62, bad63, bad64, bad65, bad66, bad67, bad68, bad69, bad70, bad71, bad72, bad73, bad74, bad75, bad76, bad77, bad78, bad79, bad80, bad81, bad82, bad83, bad84, bad85, bad86, bad87, bad88, bad89, bad90, bad91, bad92, bad93, bad94, bad95, bad96, bad97, bad98, bad99, bad100, bad101, bad102, bad103, bad104, bad105, bad106, bad107, bad108, bad109, bad110, bad111, bad112, bad113, bad114, bad115, bad116, bad117, bad118, bad119, bad120, bad121, bad122, bad123, bad124, bad125, bad126, bad127, bad128, bad129, bad130, bad131, bad132, bad133, bad134, bad135, bad136, bad137, bad138, bad139, bad140, bad141, bad142, bad143, bad144, bad145, bad146, bad147, bad148]

end OMA.PellWindow

namespace OMA.PellWindow

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Test whether the second coordinate produces an endpoint in the requested range. -/
def listed (m : ℕ) (s : Point) : Bool :=
  let t := s.2.toNat^2-1
  if t%m=0 ∧ 18 ≤ t/m ∧ t/m < 10^90 then rejected.contains (t/m) else true

private theorem checked_three : (List.range 160).all
    (fun j => listed 8 (orbit 2 1 3 (5,5) j)) = true := by decide +kernel

private theorem checked_five : ∀ s ∈ ([(7,7),(28,14),(77,35)] : List Point),
    (List.range 160).all (fun j => listed 24 (orbit 9 4 5 s j)) = true := by decide +kernel

private theorem small_root {m n y : ℕ} (hm : m ≤ 24) (hn : n < 10^90)
    (heq : y^2=m*n+1) : (y:ℤ) < 2^160 := by
  have hcap : (24:ℕ)*10^90+1 < (2^160)^2 := by decide +kernel
  have hy : y^2 < (2^160)^2 := by
    rw [heq]
    exact (Nat.add_le_add_right (Nat.mul_le_mul hm hn.le) _).trans_lt hcap
  have hlt : y < (2:ℕ)^160 := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp hy
  exact_mod_cast hlt

private theorem bounded_index {a b d : ℤ} {s : Point} {j : ℕ} (ha : 2 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 ≤ s.1) (hy : 0 < s.2)
    (hbound : (orbit a b d s j).2 < 2^160) : j < 160 := by
  have hg := (growth a b d ha hb hd s hs (by omega) j).2
  by_contra! hh
  have hlarge : (2:ℤ)^160 ≤ 2^j := pow_le_pow_right₀ (by decide) hh
  omega

private theorem listed_mem {m n y z : ℕ} (hm : 0 < m) (hmin : 18 ≤ n) (hmax : n < 10^90)
    (hy : y^2=m*n+1) (h : listed m (z,y)=true) : n ∈ rejected := by
  norm_num1 at hmax
  simpa [listed,hy,Nat.mul_div_cancel_left _ hm,hmin,hmax] using h

/-- Exact finite exclusion of all 149 endpoints in the two paired-square families.
For each endpoint a certified prime divides the falling factorial more often than the binomial. -/
theorem paired_square_exclusion {n : ℕ} (hmin : 18 ≤ n) (hmax : n < 10^90)
    (hf : (∃ y z : ℕ, y^2=8*n+1 ∧ z^2+47=24*n) ∨
          (∃ y z : ℕ, y^2=24*n+1 ∧ z^2+191=120*n)) : ¬ n.descFactorial 18 ∣ n.centralBinom := by
  apply rejected_bad
  rcases hf with ⟨y,z,hy,hz⟩ | ⟨y,z,hy,hz⟩
  · have hY : (y:ℤ)^2=8*(n:ℤ)+1 := by exact_mod_cast hy
    have hZ : (z:ℤ)^2+47=24*(n:ℤ) := by exact_mod_cast hz
    have hypos : 0 < y := by
      by_contra! h
      have hzero : y=0 := by omega
      rw [hzero] at hy
      simp at hy
    obtain ⟨s,j,hs,hj⟩ := reach 2 1 3 50 (by decide) (by decide) (by decide) (by decide) (by decide)
      y z (by exact_mod_cast hypos) (by positivity) (by linarith only [hY,hZ])
    obtain rfl := seeds_three hs
    have hsmall := small_root (by decide) hmax hy
    have hidx := bounded_index (a:=2) (b:=1) (d:=3) (j:=j) (by decide) (by decide) (by decide) hs.1 hs.2.1 (by rw [hj]; exact hsmall)
    have hh := List.all_eq_true.mp checked_three j (List.mem_range.mpr hidx)
    rw [hj] at hh
    exact listed_mem (m:=8) (by decide) hmin hmax hy hh
  · have hY : (y:ℤ)^2=24*(n:ℤ)+1 := by exact_mod_cast hy
    have hZ : (z:ℤ)^2+191=120*(n:ℤ) := by exact_mod_cast hz
    have hypos : 0 < y := by
      by_contra! h
      have hzero : y=0 := by omega
      rw [hzero] at hy
      simp at hy
    obtain ⟨s,j,hs,hj⟩ := reach 9 4 5 196 (by decide) (by decide) (by decide) (by decide) (by decide)
      y z (by exact_mod_cast hypos) (by positivity) (by linarith only [hY,hZ])
    have hmem : s ∈ ([(7,7),(28,14),(77,35)] : List Point) := by simpa using seeds_five hs
    have hsmall := small_root (by decide) hmax hy
    have hidx := bounded_index (a:=9) (b:=4) (d:=5) (j:=j) (by decide) (by decide) (by decide) hs.1 hs.2.1 (by rw [hj]; exact hsmall)
    have hh := List.all_eq_true.mp (checked_five s hmem) j (List.mem_range.mpr hidx)
    rw [hj] at hh
    exact listed_mem (m:=24) (by decide) hmin hmax hy hh

end OMA.PellWindow

#print axioms OMA.PellWindow.paired_square_exclusion
