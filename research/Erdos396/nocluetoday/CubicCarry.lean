import Mathlib

/-! Sufficient carry criteria for negative-slope fibers in the width-18 search. -/

namespace OMA.CubicCarry

open Finset

theorem borrow_block {n i p e c : ℕ} (hp : p.Prime) (hc : 2*c ≤ p)
    (hrep : i < c*p^e) (h : n+c*p^e ≡ i [MOD p^(2*e)]) :
    e ≤ n.centralBinom.factorization p := by
  let b := Nat.log p (n+n) + 2*e+1
  have hb : Nat.log p (n+n)<b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul, Nat.factorization_choose' hp hb]
  have hs : Ico (e+1) (2*e+1) ⊆
      (Ico 1 b).filter (fun j => p^j ≤ n%p^j+n%p^j) := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    let q := p^j
    have hq : 2*(c*p^e) ≤ q := by
      calc
        _ = p^e*(2*c) := by ring
        _ ≤ p^e*p := Nat.mul_le_mul_left _ hc
        _ = p^(e+1) := (pow_succ p e).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos hj1
    have hred : n+c*p^e ≡ i [MOD q] := h.of_dvd (pow_dvd_pow p (by omega : j≤2*e))
    have hcan : n ≡ q+i-c*p^e [MOD q] := by
      apply Nat.ModEq.add_right_cancel' (c*p^e)
      rw [Nat.sub_add_cancel (by omega : c*p^e ≤ q+i)]
      exact hred.trans (Nat.add_modEq_left (n:=q) (a:=i)).symm
    change n%q = (q+i-c*p^e)%q at hcan
    rw [Nat.mod_eq_of_lt (by omega : q+i-c*p^e < q)] at hcan
    change q ≤ n%q+n%q
    omega
  have hcard := card_le_card hs
  simp only [Nat.card_Ico] at hcard
  omega

theorem local_demand {n w i p : ℕ} (hw : w ≤ n) (hi : i < w)
    (hwsmall : w ≤ p) (hd : p ∣ n-i) :
    (n.descFactorial w).factorization p = (n-i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun j hj => by
    have := Finset.mem_range.mp hj; omega)]
  apply Finset.sum_eq_single i
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    have hjb := Finset.mem_range.mp hj
    have hni : n ≡ i [MOD p] := by
      have hh := Nat.modEq_zero_iff_dvd.mpr hd
      simpa [Nat.sub_add_cancel (by omega : i ≤ n)] using hh.add_right i
    have hnj : n ≡ j [MOD p] := by
      have hh := Nat.modEq_zero_iff_dvd.mpr hdj
      simpa [Nat.sub_add_cancel (by omega : j ≤ n)] using hh.add_right j
    have hij := hnj.symm.trans hni
    change j%p=i%p at hij
    rw [Nat.mod_eq_of_lt (by omega : j<p), Nat.mod_eq_of_lt (by omega : i<p)] at hij
    exact hji hij
  · simp [hi]

theorem negative_slope {n w i p e s u c H : ℕ} (hp : p.Prime) (hw : w ≤ n)
    (hi : i < w) (hwsmall : w ≤ p) (he : 0 < e) (hs : s=p^e*u)
    (hc : 2*(c*u) ≤ p) (hsmall : i<c*s) (hid : n+c*s=i+s^2*H) :
    (n.descFactorial w).factorization p ≤ n.centralBinom.factorization p := by
  have hs2 : p^(2*e) ∣ s^2*H := by
    refine ⟨u^2*H, ?_⟩
    rw [hs,mul_pow,mul_comm 2 e,pow_mul]
    ring
  have hcong : n+c*s ≡ i [MOD p^(2*e)] := by
    rw [hid]; exact Nat.add_modEq_left_iff.mpr hs2
  have hcs : c*s=(c*u)*p^e := by rw [hs]; ring
  rw [hcs] at hcong hsmall
  have hcar := borrow_block hp hc hsmall hcong
  have hi' : i ≤ n := by omega
  have hid' : (n-i)+(c*u)*p^e=s^2*H := by rw [hcs] at hid; omega
  have hpe := (pow_dvd_pow p (by omega : e ≤ 2*e)).trans hs2
  have hmul : p^e ∣ (c*u)*p^e := dvd_mul_left _ _
  have hdiv : p^e ∣ n-i := (Nat.dvd_add_left hmul).mp (hid' ▸ hpe)
  have hpd : p ∣ n-i := (dvd_pow_self p he.ne').trans hdiv
  rw [local_demand hw hi hwsmall hpd]
  apply le_trans _ hcar
  by_contra! hgt
  have hni : n-i ≠ 0 := by omega
  have hupper : p^(e+1) ∣ n-i := (hp.pow_dvd_iff_le_factorization hni).mpr (by omega)
  have hh := (pow_dvd_pow p (by omega : e+1 ≤ 2*e)).trans hs2
  have hcancel : p^(e+1) ∣ (c*u)*p^e := (Nat.dvd_add_right hupper).mp (hid' ▸ hh)
  rw [pow_succ, mul_comm (c*u)] at hcancel
  have hpd' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) hcancel
  have hcu : 0<c*u := by by_contra! hz; simp [show c*u=0 by omega] at hsmall
  have := Nat.le_of_dvd hcu hpd'
  omega

theorem cubic_fiber {n w i p e s u a x A M c : ℕ} (hp : p.Prime)
    (hw : w ≤ n) (hi : i < w) (hwsmall : w ≤ p) (he : 0 < e)
    (hM : 0 < M) (hx : x=a+M*s) (hA : A=3*a^2+c)
    (hF : M*n+A*x+a^3=M*i+A*a+x^3)
    (hs : s=p^e*u) (hc : 2*(c*u) ≤ p) (hsmall : i<c*s) :
    (n.descFactorial w).factorization p ≤ n.centralBinom.factorization p := by
  apply negative_slope hp hw hi hwsmall he hs hc hsmall (H:=3*a*M+M^2*s)
  apply Nat.eq_of_mul_eq_mul_left hM
  rw [hx,hA] at hF
  nlinarith only [hF]

theorem quiet_digit {p x d : ℕ} (hd : 2*d<p) (hx : ∀ j, 2*(x%p^j)<p^j) :
    ∀ j, 2*((p*x+d)%p^j)<p^j := by
  rintro (_ | j)
  · simp [Nat.mod_one]
  · have hj := hx j
    have hb : 2*(p*(x%p^j)+d)<p*p^j := by
      calc
        _ < p*(2*(x%p^j)+1) := by nlinarith only [hd]
        _ ≤ _ := Nat.mul_le_mul_left p (by omega)
    have h := ((Nat.mod_modEq x (p^j)).symm.mul_left' p).add_right d
    change (p*x+d)%(p*p^j) = (p*(x%p^j)+d)%(p*p^j) at h
    rw [Nat.mod_eq_of_lt (by omega : p*(x%p^j)+d < p*p^j)] at h
    rwa [pow_succ',h]

theorem quiet_shift {p x : ℕ} (hp : 0<p) (h : ∀ j, 2*(x%p^j)<p^j) (z : ℕ) :
    ∀ j, 2*((p^z*x)%p^j)<p^j := by
  induction z with
  | zero => simpa using h
  | succ z ih =>
    simpa only [pow_succ',mul_assoc,add_zero] using
      (quiet_digit (d:=0) (by omega : 2*0<p) ih)

theorem quiet_block {p x d e : ℕ} (he : 0<e) (hd : 2*d<p) (hx : ∀ j, 2*(x%p^j)<p^j) :
    ∀ j, 2*((p^e*x+d)%p^j)<p^j := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [hz,pow_succ',mul_assoc]
  exact quiet_digit hd (quiet_shift (by omega) hx z)

theorem quiet_small {p d : ℕ} (hd : 2*d<p) : ∀ j, 2*(d%p^j)<p^j := by
  simpa using (quiet_digit (x:=0) hd (by intro j; simp [pow_pos (by omega : 0<p)]))

theorem quiet_obstruction {n i p w : ℕ} (hp : p.Prime) (hi : i<w) (hd : p∣n-i)
    (hq : ∀ j, 2*(n%p^j)<p^j) : ¬n.descFactorial w ∣ n.centralBinom := by
  intro h
  have hprod : p∣n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hd.trans (dvd_prod_of_mem _ (mem_range.mpr hi))
  have hp1 : p^1 ∣ n.centralBinom := by simpa using hprod.trans h
  have hpos : 0<n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization n.centralBinom_pos.ne').mp hp1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
    (by omega : Nat.log p (n+n)<Nat.log p (n+n)+1)] at hpos
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  have he := (Finset.mem_filter.mp hj).2
  have := hq j
  omega

theorem cubic_family_rejected {p e h : ℕ} (hp : p.Prime) (hbig : 28800<p)
    (he : 0<e) (hoff : h<18) :
    let n := h + p^e*(338+p^e*(4680+p^e*14400))
    ¬ n.descFactorial 18 ∣ n.centralBinom := by
  let n := h + p^e*(338+p^e*(4680+p^e*14400))
  change ¬ n.descFactorial 18 ∣ n.centralBinom
  apply quiet_obstruction hp hoff (i:=h)
  · dsimp [n]
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
  · dsimp [n]
    have h3 := quiet_small (by omega : 2*14400<p)
    have h2 := quiet_block he (by omega : 2*4680<p) h3
    have h1 := quiet_block he (by omega : 2*338<p) h2
    have h0 := quiet_block he (by omega : 2*h<p) h1
    simpa only [add_comm] using h0

end OMA.CubicCarry
#print axioms OMA.CubicCarry.cubic_fiber
#print axioms OMA.CubicCarry.cubic_family_rejected
