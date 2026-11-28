import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
Prime factors of unitary perfect numbers, in the branch of Erdős #1052 with
even 2-adic valuation and at most one prime congruent to 2 modulo 3 having
odd exponent. For every safe prime factor r = 2*l + 1 with prime l > 3,
the theorem OMA.SafeGap.safe_prime_gap gives a prime factor P ≥ 3*r - 4.

The square obstruction used below is a special case of W. Ljunggren (1943),
Norsk Mat. Tidsskr. 25, 17–20. Its Pell sequence proof is included.
This file uses the pinned parent reduction of the open-math-agents project.
-/

namespace OMA.PrimeBase

variable {p : ℕ}

abbrev X (hp : 0 < p) (k : ℕ) := Pell.xn (a := 2 * p + 1) (by omega) k
abbrev Y (hp : 0 < p) (k : ℕ) := Pell.yn (a := 2 * p + 1) (by omega) k
def U (hp : 0 < p) (k : ℕ) := X hp k + 2 * p * Y hp k
def V (hp : 0 < p) (k : ℕ) := X hp k + 2 * (p + 1) * Y hp k

theorem disc (p : ℕ) : (2 * p + 1) * (2 * p + 1) - 1 = 4 * p * (p + 1) := by
  have : (2 * p + 1) * (2 * p + 1) = 4 * p * (p + 1) + 1 := by ring
  omega

theorem norm (hp : 0 < p) (k : ℕ) :
    X hp k ^ 2 = 1 + 4 * p * (p + 1) * Y hp k ^ 2 := by
  have h := Pell.pell_eq (a := 2 * p + 1) (by omega) k
  change X hp k * X hp k - ((2*p+1)*(2*p+1)-1)*Y hp k*Y hp k = 1 at h
  rw [disc, mul_assoc (4*p*(p+1)), ← sq, ← sq] at h
  omega

theorem succ_X (hp : 0 < p) (k : ℕ) :
    X hp (k+1) = X hp k*(2*p+1) + 4*p*(p+1)*Y hp k := by
  rw [X, Pell.xn_succ]
  change _ + ((2*p+1)*(2*p+1)-1)*_ = _
  rw [disc]

theorem succ_Y (hp : 0 < p) (k : ℕ) :
    Y hp (k+1) = X hp k + Y hp k*(2*p+1) := Pell.yn_succ _ _

theorem add_X (hp : 0 < p) (i j : ℕ) :
    X hp (i+j) = X hp i*X hp j + 4*p*(p+1)*Y hp i*Y hp j := by
  rw [X, Pell.xn_add]
  change _ + ((2*p+1)*(2*p+1)-1)*_*_ = _
  rw [disc]

theorem add_Y (hp : 0 < p) (i j : ℕ) :
    Y hp (i+j) = X hp i*Y hp j + Y hp i*X hp j := Pell.yn_add _ _ _

theorem succ_U (hp : 0 < p) (k : ℕ) :
    U hp (k+1) = (2*p+1)*U hp k + 2*p*V hp k := by
  simp only [U,V,succ_X,succ_Y]; ring

theorem succ_V (hp : 0 < p) (k : ℕ) :
    V hp (k+1) = 2*(p+1)*U hp k + (2*p+1)*V hp k := by
  simp only [U,V,succ_X,succ_Y]; ring

theorem even_X (hp : 0 < p) (k : ℕ) :
    X hp (2*k) = 1 + 2*(4*p*(p+1))*Y hp k^2 := by
  rw [two_mul, add_X]
  nlinarith only [norm hp k]

theorem odd_X (hp : 0 < p) (k : ℕ) :
    X hp (2*k+1) = 1 + 2*p*V hp k^2 := by
  rw [succ_X, two_mul k, add_X, add_Y, V]
  nlinarith only [norm hp k]

theorem odd_Y (hp : 0 < p) (k : ℕ) :
    Y hp (2*k+1) = U hp k * V hp k := by
  rw [succ_Y, two_mul k, add_X, add_Y, U, V]; ring

theorem shift_V (hp : 0 < p) (k j : ℕ) :
    V hp (k+j) = V hp k * X hp j +
      (2*(p+1)*X hp k + 4*p*(p+1)*Y hp k)*Y hp j := by
  simp only [V, add_X, add_Y]; ring

theorem index_dvd (hp : 0 < p) (i t : ℕ) :
    V hp i ∣ V hp (i + (2*i+1)*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, shift_V, odd_Y]
    exact dvd_add (dvd_mul_of_dvd_left ih _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

theorem odd_solution_index (hp : 0 < p) {u v : ℕ} (hv : Odd v)
    (hn : (p+1)*u^2 = 1+p*v^2) : ∃ k, v = V hp k := by
  have hdisc : (1+2*p*v^2)^2 = 1+4*p*(p+1)*(u*v)^2 := by
    nlinarith only [congrArg (fun z : ℕ => 4*p*v^2*z) hn]
  have hPell : (1+2*p*v^2)*(1+2*p*v^2) -
      ((2*p+1)*(2*p+1)-1)*(u*v)*(u*v) = 1 := by
    rw [disc, mul_assoc (4*p*(p+1)), ← sq, ← sq]
    omega
  obtain ⟨j, hj, _⟩ := Pell.eq_pell (a := 2*p+1) (by omega) hPell
  change 1+2*p*v^2 = X hp j at hj
  by_cases hjo : j % 2 = 1
  · refine ⟨j/2, ?_⟩
    have hj' : j = 2*(j/2)+1 := by omega
    conv_rhs at hj => rw [hj']
    rw [odd_X] at hj
    have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) (Nat.add_left_cancel hj)
    nlinarith only [he]
  · have hj' : j = 2*(j/2) := by omega
    conv_rhs at hj => rw [hj']
    rw [even_X] at hj
    have hmul : 2*p*v^2 = 2*p*(4*(p+1)*Y hp (j/2)^2) := by
      nlinarith only [hj]
    have hv2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) hmul
    have heven : Even (v^2) := by
      rw [hv2]
      exact (show Even 4 by decide).mul_right _ |>.mul_right _
    have hodd := Nat.odd_iff.mp (show Odd (v^2) from hv.pow)
    have hev := Nat.even_iff.mp heven
    omega

theorem mod_p (hp : 0 < p) (k : ℕ) :
    (U hp k : ZMod p) = 1 ∧ (V hp k : ZMod p) = 2*(k : ZMod p)+1 := by
  induction k with
  | zero => simp [U,V,X,Y]
  | succ k ih =>
    rw [succ_U, succ_V]
    push_cast
    simp [ih.1, ih.2]
    ring

theorem mod_square (hp : 0 < p) (k : ℕ) :
    3*(U hp k : ZMod (p^2)) = 3+6*p*k*(k+1) ∧
    3*(V hp k : ZMod (p^2)) = (2*k+1)*(3+2*p*k*(k+1)) := by
  have hz : (p : ZMod (p^2))^2 = 0 := by
    exact_mod_cast (ZMod.natCast_self (p^2))
  induction k with
  | zero => simp [U,V,X,Y]
  | succ k ih =>
    rw [succ_U,succ_V]
    push_cast
    constructor
    · rw [show 3*((2*(p:ZMod (p^2))+1)*U hp k+2*p*V hp k) =
          (2*p+1)*(3*U hp k)+2*p*(3*V hp k) by ring, ih.1, ih.2]
      ring_nf
      simp [hz]
    · rw [show 3*(2*((p:ZMod (p^2))+1)*U hp k+(2*p+1)*V hp k) =
          2*(p+1)*(3*U hp k)+(2*p+1)*(3*V hp k) by ring, ih.1, ih.2]
      ring_nf
      simp [hz]

theorem index_obstruction {p : ℕ} (hp : p.Prime) (hpodd : 2 < p) :
    let i := (p-1)/2
    p < V hp.pos i ∧ ¬p^2 ∣ V hp.pos i := by
  let i := (p-1)/2
  have hodd := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
  have hi : 2*i+1 = p := by dsimp [i]; omega
  have hip : 0 < i := by omega
  change p < V hp.pos i ∧ ¬p^2 ∣ V hp.pos i
  constructor
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
    rw [hj,succ_V]
    have hv : 1 ≤ V hp.pos j := by
      have h := Pell.x_pos (a := 2*p+1) (by omega) j
      change 0 < X hp.pos j at h
      dsimp [V]
      omega
    have hmul := Nat.mul_le_mul_left (2*p+1) hv
    omega
  · by_cases hp3 : p = 3
    · have hspecial : ∀ (n : ℕ) (h : 0 < n), n = 3 → ¬ n^2 ∣ V h ((n-1)/2) := by
        rintro _ h rfl
        change ¬9 ∣ 15
        decide
      exact hspecial p hp.pos hp3
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hmod := (mod_square hp.pos i).2
      have hidx : 2*(i : ZMod (p^2))+1 = p := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (fun x : ℕ => (x : ZMod (p^2))) hi
      rw [hz, mul_zero, hidx] at hmod
      have hzp : (p : ZMod (p^2))^2 = 0 := by
        exact_mod_cast (ZMod.natCast_self (p^2))
      have h3 : (3*p : ZMod (p^2)) = 0 := by
        linear_combination -hmod - 2*(i:ZMod (p^2))*(i+1)*hzp
      have hd' : p^2 ∣ 3*p := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h3)
      rw [sq] at hd'
      have h3d : p ∣ 3 := Nat.dvd_of_mul_dvd_mul_right hp.pos hd'
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)

theorem no_square_prime_base (p l y : ℕ) (hp : p.Prime) (hpp : 2 < p)
    (hl : l.Prime) (hlbig : 3 < l) : 1+p^l ≠ (p+1)*y^2 := by
  intro heq
  let m := (l-1)/2
  have hlodd := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hex : l = 2*m+1 := by dsimp [m]; omega
  have hm : m ≠ 0 := by omega
  have hpow : p^l = p*(p^m)^2 := by
    conv_lhs => rw [hex, pow_succ, mul_comm 2 m, pow_mul]
    ring
  have hpOdd := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨j,hj⟩ := odd_solution_index hp.pos (show Odd (p^m) from hpOdd.pow)
    (by rw [← hpow]; exact heq.symm)
  have hpV : p ∣ V hp.pos j := hj ▸ dvd_pow_self p hm
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hpV
  rw [(mod_p hp.pos j).2] at hzero
  have hd : p ∣ 2*j+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hzero)
  let i := (p-1)/2
  have hindex : 2*i+1 = p := by dsimp [i]; have := Nat.odd_iff.mp hpOdd; omega
  obtain ⟨u,hu⟩ := hd
  have huOdd : Odd u := (Nat.odd_mul.mp (hu ▸ (show Odd (2*j+1) from ⟨_,rfl⟩))).2
  obtain ⟨t,rt⟩ := huOdd
  have hind : j = i + (2*i+1)*t := by
    rw [hindex]
    rw [rt, Nat.mul_add, mul_one] at hu
    nlinarith only [hu, hindex]
  have hdiv := index_dvd hp.pos i t
  rw [← hind, ← hj] at hdiv
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  obtain ⟨hlt, hn2⟩ := index_obstruction hp hpp
  change p < V hp.pos i at hlt
  change ¬ p^2 ∣ V hp.pos i at hn2
  rw [ha] at hlt hn2
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  exact hn2 (pow_dvd_pow p ha2)

end OMA.PrimeBase

namespace OMA.SafeGap

theorem odd_exponent {r p e : ℕ} (hr : r.Prime) (hr4 : r % 4 = 3)
    (hd : r ∣ 1 + p ^ e) : e % 2 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  by_contra h
  have he : e = (e / 2) * 2 := by omega
  have hz := (ZMod.natCast_eq_zero_iff (1 + p ^ e) r).mpr hd
  push_cast at hz
  rw [he, pow_mul] at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by linear_combination hz :
    ((p : ZMod r) ^ (e / 2)) ^ 2 = -1) hr4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

theorem order_witness {t p e : ℕ} (ht : t.Prime) (he : Odd e)
    (hdiv : t ∣ 1 + p ^ e) (hlin : ¬ t ∣ p + 1) :
    ∃ m : ℕ, m ≠ 1 ∧ m ∣ e ∧ m ∣ t - 1 := by
  let : Fact t.Prime := ⟨ht⟩
  let x := -(p : ZMod t)
  have hzero := (ZMod.natCast_eq_zero_iff (1 + p ^ e) t).mpr hdiv
  push_cast at hzero
  have hpow : x ^ e = 1 := by
    dsimp [x]
    rw [he.neg_pow]
    linear_combination -hzero
  have hx : x ≠ 0 := by
    intro hz
    have he0 : e ≠ 0 := by have := Nat.odd_iff.mp he; omega
    simp [hz, zero_pow he0] at hpow
  refine ⟨orderOf x, ?_, orderOf_dvd_of_pow_eq_one hpow,
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)⟩
  intro hone
  have hh := orderOf_eq_one_iff.mp hone
  apply hlin
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  dsimp [x] at hh
  linear_combination -hh

theorem quotient_order {p d Q t : ℕ} (hd : d.Prime) (ho : Odd d)
    (hdlin : ¬ d ∣ p + 1) (hQ : 1 + p ^ d = (p + 1) * Q)
    (hm : Q ≡ d [MOD p + 1]) (ht : t.Prime) (htQ : t ∣ Q) :
    d ∣ t - 1 := by
  have hlin : ¬ t ∣ p + 1 := by
    intro h
    have heq := hm.of_dvd h
    change Q % t = d % t at heq
    have htd : t ∣ d := Nat.dvd_of_mod_eq_zero
      (heq.symm.trans (Nat.mod_eq_zero_of_dvd htQ))
    have he := (Nat.prime_dvd_prime_iff_eq ht hd).mp htd
    exact hdlin (he ▸ h)
  have htout : t ∣ 1 + p ^ d := hQ ▸ dvd_mul_of_dvd_right htQ _
  obtain ⟨m, hne, hmd, hmt⟩ := order_witness ht ho htout hlin
  rcases (Nat.dvd_prime hd).mp hmd with hm1 | rfl
  · exact (hne hm1).elim
  · exact hmt

theorem stage_dvd {p d e : ℕ} (hd : d ∣ e) (ho : Odd e) :
    1 + p ^ d ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := hd
  have hk := (Nat.odd_mul.mp ho).2
  have hh := hk.nat_add_dvd_pow_add_pow (p ^ d) 1
  simpa [← pow_mul, add_comm] using hh

theorem safe_mod_three {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hs : r = 2 * l + 1) (hlbig : 3 < l) : l % 3 = 2 ∧ r % 3 = 2 := by
  have hln : l % 3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have hrn : r % 3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  omega

theorem output_valuation {l r p e k : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hlbig : 3 < l) (he : Odd e) (hle : l ∣ e) (hre : ¬ r ∣ e)
    (hlin : ¬ r ∣ p + 1) (hstage : 1 + p ^ l = (p + 1) * r ^ k) :
    (1 + p ^ e).factorization r = k := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at hstage
    have := lt_self_pow₀ hp.one_lt (show 1 < l by omega)
    omega
  have hrd : r ∣ p ^ l + 1 := by
    rw [add_comm, hstage]
    exact dvd_mul_of_dvd_right (dvd_pow_self r hk) _
  obtain ⟨m, hm⟩ := hle
  have hom : Odd m := (Nat.odd_mul.mp (hm ▸ he)).2
  obtain ⟨W, hW, hWmod⟩ := exists_quot_mod (z := p ^ l) hom
  have hWne : W ≠ 0 := by intro h; simp [h] at hW
  have hrW : ¬ r ∣ W := by
    intro hd
    have hmod : W ≡ m [MOD r] := Nat.ModEq.of_dvd hrd hWmod
    change W % r = m % r at hmod
    apply hre
    rw [hm]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero
      (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd))) _
  have hrpos := hr.pos
  rw [hm, pow_mul, hW, add_comm (p ^ l) 1, hstage,
    Nat.factorization_mul (by positivity) hWne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (pow_ne_zero _ hr.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hlin, Nat.factorization_pow_self hr,
    Nat.factorization_eq_zero_of_not_dvd hrW]
  omega

theorem residue_of_odd_stage {l r p k : ℕ} (hr3 : r % 3 = 2) (hl : l ≠ 0)
    (hk : Odd k) (hstage : 1 + p ^ l = (p + 1) * r ^ k) : p % 3 = 2 := by
  have hrk : r ^ k ≡ 2 [MOD 3] := by
    obtain ⟨t, rfl⟩ := hk
    have h := (show r ≡ 2 [MOD 3] from hr3).pow (2 * t + 1)
    have h2 : (2:ℕ) ^ (2 * t + 1) ≡ 2 [MOD 3] := by
      rw [pow_succ, pow_mul]
      have h4 := (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow t
      simpa using h4.mul_right 2
    exact h.trans h2
  by_contra hn
  have hcompare := congrArg (fun x : ℕ => x % 3) hstage
  change (1 + p ^ l) % 3 = ((p + 1) * r ^ k) % 3 at hcompare
  rw [Nat.add_mod 1 (p ^ l), Nat.mul_mod (p + 1) (r ^ k), Nat.add_mod p 1] at hcompare
  have hp0 : p % 3 = 0 ∨ p % 3 = 1 := by omega
  rcases hp0 with hp0 | hp1
  · have hpL : p ^ l ≡ 0 [MOD 3] := by
      simpa [zero_pow hl] using (show p ≡ 0 [MOD 3] from hp0).pow l
    change p ^ l % 3 = 0 at hpL
    change r ^ k % 3 = 2 at hrk
    simp [hp0, hpL, hrk] at hcompare
  · have hpL : p ^ l ≡ 1 [MOD 3] := by
      simpa using (show p ≡ 1 [MOD 3] from hp1).pow l
    change p ^ l % 3 = 1 at hpL
    change r ^ k % 3 = 2 at hrk
    simp [hp1, hpL, hrk] at hcompare

theorem half_index {l r p e : ℕ} (hl : l.Prime) (hr : r.Prime) (hs : r = 2 * l + 1)
    (ho : Odd e) (hd : r ∣ 1 + p ^ e) (hnlin : ¬r ∣ p + 1) : l ∣ e := by
  obtain ⟨m, hm, hme, hmr⟩ := order_witness hr ho hd hnlin
  have hm2 : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    obtain ⟨k, hk⟩ := h.trans hme
    have := Nat.odd_iff.mp ho
    omega)).symm
  rw [show r-1 = 2 * l by omega] at hmr
  rcases (Nat.dvd_prime hl).mp (hm2.dvd_of_dvd_mul_left hmr) with h | rfl
  · exact (hm h).elim
  · exact hme

theorem prime_of_quotient {d p Q t : ℕ} (hd : d.Prime) (ho : Odd d)
    (hQ : 1 + p ^ d = (p + 1) * Q) (hm : Q ≡ d [MOD p + 1]) (ht : t.Prime) (htQ : t ∣ Q) :
    (t = d ∧ d ∣ p + 1) ∨ d ∣ t-1 := by
  by_cases hlin : t ∣ p + 1
  · have h := hm.of_dvd hlin
    change Q % t = d % t at h
    have he := (Nat.prime_dvd_prime_iff_eq ht hd).mp
      (Nat.dvd_of_mod_eq_zero (h.symm.trans (Nat.mod_eq_zero_of_dvd htQ)))
    exact Or.inl ⟨he, he ▸ hlin⟩
  · have hout : t ∣ 1 + p ^ d := hQ ▸ dvd_mul_of_dvd_right htQ _
    obtain ⟨m, hm1, hmd, hmt⟩ := order_witness ht ho hout hlin
    rcases (Nat.dvd_prime hd).mp hmd with h | rfl
    · exact (hm1 h).elim
    · exact Or.inr hmt

theorem prime_stage {d p e : ℕ} (hd : d.Prime) (ho : Odd d) (hp : p.Prime)
    (he : Odd e) (hde : d ∣ e) (hnlin : ¬d ∣ p + 1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ 1 + p ^ e ∧ d ∣ t-1 := by
  obtain ⟨Q, hQ, hm⟩ := exists_quot_mod (z:=p) ho
  have hQbig : 1 < Q := by
    have hgt := lt_self_pow₀ hp.one_lt hd.one_lt
    by_contra! h
    have hh := Nat.mul_le_mul_left (p + 1) h
    rw [mul_one] at hh
    omega
  obtain ⟨t, ht, htQ⟩ := Nat.exists_prime_and_dvd hQbig.ne'
  have hout : t ∣ 1 + p ^ d := hQ ▸ dvd_mul_of_dvd_right htQ _
  exact ⟨t, ht, hout.trans (stage_dvd hde he), quotient_order hd ho hnlin hQ hm ht htQ⟩

theorem primitive_interval {l r t : ℕ} (hl : l.Prime) (hr : r.Prime) (hs : r = 2 * l + 1)
    (hlbig : 3 < l) (ht : t.Prime) (hd : l ∣ t-1) (hsmall : t < 6 * l + 1) : t = r := by
  have hlodd := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have h2 := ht.two_le
  have ht2 : t ≠ 2 := by rintro rfl; norm_num at hd; omega
  have hto := Nat.odd_iff.mp (ht.eq_two_or_odd'.resolve_left ht2)
  obtain ⟨j, hj⟩ := hd
  have hj6 : j < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left l h
    omega
  have hl3 := (safe_mod_three hl hr hs hlbig).1
  have ht3 : t % 3 ≠ 0 ∨ t = 3 := by
    by_cases h : t % 3 = 0
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inl h
  interval_cases j <;> simp only [Nat.mul_zero, Nat.mul_succ] at hj <;> omega

theorem small_multiple {l p : ℕ} (hl : l.Prime) (hlbig : 3 < l) (hl3 : l % 3 = 2)
    (hp : p.Prime) (hpodd : Odd p) (hd : l ∣ p + 1) (hsmall : p < 6 * l-1) : p + 1 = 4 * l := by
  obtain ⟨j, hj⟩ := hd
  have hj6 : j < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left l h
    omega
  have hlo := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hpo := Nat.odd_iff.mp hpodd
  have hp3 : p % 3 ≠ 0 ∨ p = 3 := by
    by_cases h : p % 3 = 0
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inl h
  interval_cases j <;> simp only [Nat.mul_zero, Nat.mul_succ] at hj <;> omega

theorem quotient_val_one {l p Q : ℕ} (hl : l.Prime) (hlo : Odd l) (hd : l ∣ p + 1)
    (hQ : 1 + p ^ l = (p + 1) * Q) : padicValNat l Q = 1 := by
  let : Fact l.Prime := ⟨hl⟩
  have hnd : ¬l ∣ p := by
    intro h
    exact hl.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have h := padicValNat.pow_add_pow hlo (y:=1) hd hnd hlo
  have hQ0 : Q ≠ 0 := by intro hz; simp [hz] at hQ
  rw [one_pow, add_comm (p ^ l) 1, hQ, padicValNat.mul (by positivity) hQ0,
    padicValNat.self hl.one_lt] at h
  omega

theorem exceptional_stage_impossible {l r p k : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hlbig : 3 < l) (hs : r = 2 * l + 1) (hp4 : p + 1 = 4 * l)
    (hstage : 1 + p ^ l = (p + 1) * (l * r ^ k)) (hmod : l * r ^ k ≡ l [MOD p + 1]) : False := by
  have hres := safe_mod_three hl hr hs hlbig
  have hlodd := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hr4 : r % 4 = 3 := by omega
  have hmod4 : r ^ k ≡ 1 [MOD 4] := by
    rw [hp4, mul_comm 4 l] at hmod
    apply Nat.ModEq.mul_left_cancel' hl.ne_zero
    simpa using hmod
  have hk : Even k := by
    by_contra hn
    have hko := Nat.not_even_iff_odd.mp hn
    obtain ⟨j, rfl⟩ := hko
    have hj := (show r ≡ 3 [MOD 4] from hr4).pow (2 * j + 1)
    have h3 : (3:ℕ) ^ (2 * j + 1) ≡ 3 [MOD 4] := by
      rw [pow_succ, pow_mul]
      simpa using ((show 3 ^ 2 ≡ 1 [MOD 4] by decide).pow j).mul_right 3
    have he := (hj.trans h3).symm.trans hmod4
    exact (by decide : ¬ (3:ℕ) ≡ 1 [MOD 4]) he
  have hp3 : p ≡ 1 [MOD 3] := by change p % 3 = 1; omega
  have hpow : r ^ k ≡ 1 [MOD 3] := by
    obtain ⟨j, hj⟩ := hk
    rw [hj, ← two_mul, pow_mul]
    have hh : r ^ 2 ≡ 1 [MOD 3] :=
      ((show r ≡ 2 [MOD 3] from hres.2).pow 2).trans (by decide)
    simpa using hh.pow j
  have hla : 1 + p ^ l ≡ 2 [MOD 3] := by simpa using (hp3.pow l).add_left 1
  have hpplus : p + 1 ≡ 2 [MOD 3] := hp3.add_right 1
  have hrhs := hpplus.mul ((show l ≡ 2 [MOD 3] from hres.1).mul hpow)
  rw [hstage] at hla
  have he := hla.symm.trans hrhs
  exact (by decide : ¬ (2:ℕ) ≡ 2 * (2 * 1) [MOD 3]) he

theorem restricted_stage {l r p e : ℕ} (hl : l.Prime) (hr : r.Prime) (hs : r = 2 * l + 1)
    (hlbig : 3 < l) (hp : p.Prime) (hpodd : Odd p) (hpbound : p < 6 * l-1)
    (he : Odd e) (hd : r ∣ 1 + p ^ e)
    (hsupp : ∀ t, t.Prime → t ∣ 1 + p ^ e → t < 6 * l-1 ∧ t ≠ 2 * r + 1) :
    ∃ k : ℕ, 1 + p ^ l = (p + 1) * r ^ k ∧ l ∣ e ∧ ¬r ∣ e ∧ ¬r ∣ p + 1 := by
  have hres := safe_mod_three hl hr hs hlbig
  have hlo := hl.eq_two_or_odd'.resolve_left (by omega)
  have hro := hr.eq_two_or_odd'.resolve_left (by omega)
  have hnlin : ¬r ∣ p + 1 := by
    intro hd'
    have := small_multiple hr (by omega) hres.2 hp hpodd hd' (by omega)
    omega
  have hle := half_index hl hr hs he hd hnlin
  have hre : ¬r ∣ e := by
    intro h
    obtain ⟨t, ht, hout, hord⟩ := prime_stage hr hro hp he h hnlin
    obtain ⟨htb, htne⟩ := hsupp t ht hout
    have h2 := ht.two_le
    have ht2 : t ≠ 2 := by rintro rfl; norm_num at hord; omega
    have hto := Nat.odd_iff.mp (ht.eq_two_or_odd'.resolve_left ht2)
    have hrod := Nat.odd_iff.mp hro
    obtain ⟨j, hj⟩ := hord
    have hj3 : j<3 := by
      by_contra! hj'
      have := Nat.mul_le_mul_left r hj'
      omega
    interval_cases j <;> simp only [Nat.mul_zero, Nat.mul_succ] at hj <;> omega
  obtain ⟨Q, hQ, hm⟩ := exists_quot_mod (z:=p) hlo
  have hQ0 : Q ≠ 0 := by intro hz; simp [hz] at hQ
  have allQ : ∀ t, t.Prime → t ∣ Q → (t = l ∧ l ∣ p + 1) ∨ t = r := by
    intro t ht htQ
    rcases prime_of_quotient hl hlo hQ hm ht htQ with hex | hprim
    · exact Or.inl hex
    · have hto : t ∣ 1 + p ^ l := hQ ▸ dvd_mul_of_dvd_right htQ _
      have hb := (hsupp t ht (hto.trans (stage_dvd hle he))).1
      exact Or.inr (primitive_interval hl hr hs hlbig ht hprim (by omega))
  by_cases hdlin : l ∣ p + 1
  · let : Fact l.Prime := ⟨hl⟩
    have hv := quotient_val_one hl hlo hdlin hQ
    have hlQ : l ∣ Q := by
      have h1 : l ^ 1 ∣ Q := (padicValNat_dvd_iff_le hQ0).mpr (by omega)
      simpa using h1
    obtain ⟨W, hW⟩ := hlQ
    have hw0 : W ≠ 0 := by rintro rfl; simp at hW; omega
    have hnW : ¬l ∣ W := by
      intro h
      have h2 : l ^ 2 ∣ Q := by rw [hW, sq]; exact Nat.mul_dvd_mul_left l h
      have := (padicValNat_dvd_iff_le hQ0).mp h2
      omega
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=r) hw0 (by
      intro t ht htw
      have htQ : t ∣ Q := hW ▸ dvd_mul_of_dvd_right htw _
      rcases allQ t ht htQ with ⟨rfl, _⟩ | h
      · exact (hnW htw).elim
      · exact h)
    have hp4 := small_multiple hl hlbig hres.1 hp hpodd hdlin hpbound
    rw [hW, hpow] at hQ hm
    exact (exceptional_stage_impossible hl hr hlbig hs hp4 hQ hm).elim
  · have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=r) hQ0 (by
      intro t ht htQ
      exact (allQ t ht htQ).resolve_left (fun h => hdlin h.2))
    exact ⟨_, hpow ▸ hQ, hle, hre, hnlin⟩

theorem gap_or_successor {n r l q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrn : r ∈ n.primeFactors) (hl : l.Prime) (hlbig : 3 < l) (hs : r = 2 * l + 1)
    (ha : n.factorization 2 % 2 = 0)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) :
    (∃ P ∈ n.primeFactors, 6 * l-1 ≤ P) ∨ 2 * r + 1 ∈ n.primeFactors := by
  by_contra! hfail
  obtain ⟨hmax, hsucc⟩ := hfail
  have hr := Nat.prime_of_mem_primeFactors hrn
  have hr3 := (safe_mod_three hl hr hs hlbig).2
  have hlo := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hr4 : r % 4 = 3 := by omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have src : ∀ p ∈ n.primeFactors, r ∣ 1 + p ^ n.factorization p →
      p = q ∧ (1 + p ^ n.factorization p).factorization r % 2 = 1 := by
    intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he := odd_exponent hr hr4 hd
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hsupp : ∀ t, t.Prime → t ∣ 1 + p ^ n.factorization p → t < 6 * l-1 ∧ t ≠ 2 * r + 1 := by
      intro t ht htd
      have hdprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hp htd
      rcases ht.dvd_mul.mp hdprod with h2 | htn
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        constructor <;> omega
      · have hmem := Nat.mem_primeFactors.mpr ⟨ht, htn, hn.2.ne'⟩
        exact ⟨hmax t hmem, fun hh => hsucc (hh ▸ hmem)⟩
    obtain ⟨k, hstage, hle, hre, hlin⟩ := restricted_stage hl hr hs hlbig hpp
      (hpp.eq_two_or_odd'.resolve_left hp2) (hmax p hp) (Nat.odd_iff.mpr he) hd hsupp
    have hk : Odd k := by
      apply Nat.odd_iff.mpr
      by_contra hh
      have hke : k = (k/2) * 2 := by omega
      exact OMA.PrimeBase.no_square_prime_base p l (r ^ (k/2)) hpp (by have := hpp.two_le; omega)
        hl hlbig (by simpa only [← pow_mul, ← hke] using hstage)
    have hp3 := residue_of_odd_stage hr3 (by omega) hk hstage
    exact ⟨huniq p hp hp3 he, by
      rw [output_valuation hr hpp hlbig (Nat.odd_iff.mpr he) hle hre hlin hstage]
      exact Nat.odd_iff.mp hk⟩
  have hdprod : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrn) _
  obtain ⟨p, hp, hd⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdprod
  obtain ⟨hpq, heodd⟩ := src p hp hd
  subst q
  have hr2 : ¬r ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hv := congrArg (fun z : ℕ => z.factorization r) hbal
  change (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)).factorization r =
    (2 * n).factorization r at hv
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr2, zero_add] at hv
  rw [Finset.sum_eq_single p] at hv
  · have hro : n.factorization r % 2 = 1 := hv ▸ heodd
    have heq := huniq r hrn hr3 hro
    subst p
    have hre0 : n.factorization r ≠ 0 := by omega
    have hd1 : r ∣ 1 := (Nat.dvd_add_left (dvd_pow_self r hre0)).mp hd
    exact hr.not_dvd_one hd1
  · intro t ht htp
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => htp (src t ht h).1)
  · exact fun h => (h hp).elim


theorem safe_prime_gap {n r l q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrn : r ∈ n.primeFactors) (hl : l.Prime) (hlbig : 3 < l) (hs : r = 2 * l + 1)
    (ha : n.factorization 2 % 2 = 0)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) :
    ∃ P ∈ n.primeFactors, 3 * r-4 ≤ P := by
  rcases gap_or_successor hn hrn hl hlbig hs ha huniq with ⟨P, hP, hb⟩ | hnext
  · exact ⟨P, hP, by omega⟩
  · have hr := Nat.prime_of_mem_primeFactors hrn
    rcases gap_or_successor hn hnext hr (by omega) rfl ha huniq with ⟨P, hP, hb⟩ | h2
    · exact ⟨P, hP, by omega⟩
    · exact ⟨_, h2, by omega⟩

end OMA.SafeGap

#print axioms OMA.SafeGap.safe_prime_gap
