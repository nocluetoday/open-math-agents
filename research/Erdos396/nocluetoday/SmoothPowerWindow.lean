import SmoothParameters

/-! A fixed-width version of the Balog–Wooley cyclotomic construction over the naturals. -/

namespace OMA.SmoothParameters
open Finset Polynomial

theorem cyclotomic_factor_bound {p z d : ℕ} (hp : p.Prime) (hz : 1 < z)
    (hd : 0 < d) (hodd : Odd d) (hdiv : p ∣ z^d+1) : p ≤ (z+1)^d.totient := by
  let E := 2*d
  have hE : 0<E := by dsimp [E]; omega
  have hpd : (p:ℤ) ∣ (z:ℤ)^d+1 := by exact_mod_cast hdiv
  have hprod : (∏ j∈E.divisors, (cyclotomic j ℤ).eval (z:ℤ)) = (z:ℤ)^E-1 := by
    have h := congrArg (Polynomial.eval (z:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hE ℤ)
    simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] using h
  have hpt : (p:ℤ) ∣ ∏ j∈E.divisors, (cyclotomic j ℤ).eval (z:ℤ) := by
    rw [hprod,show E=d*2 by dsimp [E]; omega,pow_mul,show ((z:ℤ)^d)^2-1=((z:ℤ)^d-1)*((z:ℤ)^d+1) by ring]
    exact dvd_mul_of_dvd_right hpd _
  obtain ⟨j,hj,hpj⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp hpt
  have hjd := Nat.dvd_of_mem_divisors hj
  have hφ : j.totient≤d.totient := by
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hE) (Nat.totient_dvd_of_dvd hjd)
    simpa only [E,Nat.totient_two_mul_of_odd hodd] using h
  have hzR : (1:ℝ)<z := by exact_mod_cast hz
  have hand : (((cyclotomic j ℤ).eval (z:ℤ) : ℤ):ℝ) = (cyclotomic j ℝ).eval (z:ℝ) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom ℝ) (cyclotomic j ℤ) (z:ℤ)
    simpa only [map_cyclotomic_int,Int.coe_castRingHom,Int.cast_natCast] using h.symm
  have hposR : 0 < (cyclotomic j ℝ).eval (z:ℝ) :=
    lt_of_lt_of_le (pow_pos (by linarith : (0:ℝ)<z-1) _)
      (sub_one_pow_totient_le_cyclotomic_eval (n:=j) hzR)
  have hposZ : 0 < (cyclotomic j ℤ).eval (z:ℤ) := by
    rw [←hand] at hposR
    exact_mod_cast hposR
  have hle := Int.le_of_dvd hposZ hpj
  have hleR : (p:ℝ) ≤ (cyclotomic j ℝ).eval (z:ℝ) := by
    rw [←hand]; exact_mod_cast hle
  have ht := (hleR.trans (cyclotomic_eval_le_add_one_pow_totient hzR j)).trans
    (pow_le_pow_right₀ (by linarith : (1:ℝ)≤z+1) hφ)
  exact_mod_cast ht

/-- Each F(t)-i is eventually F(t)^(1/k)-smooth, with one F and one
threshold simultaneously valid for every offset in the width-w window. -/
theorem smooth_power_window (w k : ℕ) : ∃ A D T : ℕ, 0<A ∧ 0<D ∧
    ∀ t≥T, ∀ i<w, ∀ p : ℕ, p.Prime → p ∣ A*t^D+w-i → p^k≤A*t^D+w := by
  obtain ⟨A,D,hA,hD,hshape⟩ := common_exponents w k
  refine ⟨A,D,2+2^(k*D)+w^k,hA,hD,?_⟩
  intro t ht i hi p hp hdiv
  let j := w-i
  have hj : 0<j := by dsimp [j]; omega
  have hjw : j≤w := Nat.sub_le _ _
  obtain ⟨d,b,hd,hodd,hDD,hsmall,heA⟩ := hshape j hj hjw
  have hb : 0<b := by by_contra! hh; simp [show b=0 by omega,zero_pow hd.ne'] at heA; omega
  obtain ⟨q,hq⟩ := hDD
  have hq0 : q≠0 := by rintro rfl; simp at hq; omega
  let z := b*t^q
  have ht2 : 2≤t := ((Nat.le_add_right 2 _).trans (Nat.le_add_right _ _)).trans ht
  have hwt : w^k≤t := (Nat.le_add_left _ _).trans ht
  have hkt : 2^(k*D)≤t := ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans ht
  have htz : t≤z := by
    calc
      t ≤ t^q := Nat.le_self_pow hq0 _
      _ ≤ b*t^q := by have := Nat.mul_le_mul_right (t^q) (show 1≤b by omega); simpa [z] using this
  have hid : A*t^D+w-i = j*(z^d+1) := by
    have hw : w=i+j := by dsimp [j]; omega
    rw [Nat.add_sub_assoc hi.le,heA,hq,mul_comm d q,pow_mul]
    dsimp only [z,j]
    ring
  rw [hid] at hdiv
  rcases hp.dvd_mul.mp hdiv with hpj | hpZ
  · have hple := Nat.le_of_dvd hj hpj
    have hpow := Nat.pow_le_pow_left (hple.trans hjw) k
    have htF : t ≤ A*t^D+w := by
      have htD := Nat.le_self_pow hD.ne' t
      have hmul := Nat.mul_le_mul_right (t^D) (show 1≤A by omega)
      rw [one_mul] at hmul
      omega
    exact hpow.trans (hwt.trans htF)
  · have hpbound := cyclotomic_factor_bound hp (by omega : 1<z) hd hodd hpZ
    have hdD := Nat.le_of_dvd hD (show d∣D from ⟨q,hq⟩)
    have hφD := (Nat.totient_le d).trans hdD
    let e := k*d.totient
    have hze : 2^e≤z := by
      have he := Nat.mul_le_mul_left k hφD
      have hh := Nat.pow_le_pow_right (by decide : 0<2) he
      dsimp only [e]
      omega
    have hk1 : e+1≤d := by dsimp [e]; omega
    have hpstep := Nat.pow_le_pow_left hpbound k
    rw [←pow_mul,mul_comm d.totient k] at hpstep
    have hlast : z^d ≤ A*t^D+w := by
      have hm := Nat.mul_le_mul_right (z^d+1) (show 1≤j by omega)
      rw [one_mul] at hm
      omega
    calc
      p^k ≤ (z+1)^e := hpstep
      _ ≤ (2*z)^e := Nat.pow_le_pow_left (by omega) e
      _ = 2^e*z^e := mul_pow ..
      _ ≤ z*z^e := Nat.mul_le_mul_right _ hze
      _ = z^(e+1) := (pow_succ' ..).symm
      _ ≤ z^d := Nat.pow_le_pow_right (by omega) hk1
      _ ≤ _ := hlast

end OMA.SmoothParameters

#print axioms OMA.SmoothParameters.smooth_power_window
