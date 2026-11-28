import Mathlib

/-! Simultaneous smooth values of translated powers, by disjoint cyclotomic exponents.
The construction specializes the method of Balog and Wooley (1998) to consecutive shifts. -/

namespace OMA.SmoothParameters
open Finset

theorem prime_tail (B k : ℕ) : ∃ S : Finset ℕ, (∀ p∈S, p.Prime ∧ B < p) ∧
    (k:ℝ)/2 ≤ ∑ p∈S, (1:ℝ)/p := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hSum⟩ := ih
    let L := max B (S.sup id)+1
    let U := (4^(L.primesBelow.card+1)).succ.primesBelow \ L.primesBelow
    have hU (p) (hp : p∈U) : p.Prime ∧ L ≤ p := by
      obtain ⟨hpU,hpL⟩ := mem_sdiff.mp hp
      have pr := (Nat.mem_primesBelow.mp hpU).2
      exact ⟨pr, by by_contra! hn; exact hpL (Nat.mem_primesBelow.mpr ⟨hn,pr⟩)⟩
    have hL : B < L := by dsimp [L]; omega
    refine ⟨S∪U,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hS p h
      · exact ⟨(hU p h).1,hL.trans_le (hU p h).2⟩
    · have hdis : Disjoint S U := by
        apply disjoint_left.mpr
        intro p hp hu
        have lower := (hU p hu).2
        have upper : p ≤ S.sup id := le_sup (f:=id) hp
        dsimp [L] at lower
        omega
      rw [sum_union hdis]
      have tail := one_half_le_sum_primes_ge_one_div L
      change (1:ℝ)/2 ≤ ∑ p∈U, (1:ℝ)/p at tail
      push_cast
      linarith

theorem totient_product (S : Finset ℕ) (hS : ∀ p∈S, p.Prime) :
    (∏ p∈S, p).totient = ∏ p∈S, (p-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpr := hS p (mem_insert_self ..)
    have hS' : ∀ q∈S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q∈S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hpr.coprime_iff_not_dvd.mpr
      intro h
      have hEq := (Nat.prime_dvd_prime_iff_eq hpr (hS' q hq)).mp h
      exact hp (hEq ▸ hq)
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul hcop,ih hS',Nat.totient_prime hpr]

theorem one_add_sum_le_product (S : Finset ℕ) :
    1+(∑ p∈S, (1:ℝ)/p) ≤ ∏ p∈S, (1+1/(p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have hsum : 0 ≤ ∑ q∈S,(1:ℝ)/q := Finset.sum_nonneg (by intros; positivity)
    have hinv : 0 ≤ 1/(p:ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+1/(p:ℝ))
    nlinarith only [h,mul_nonneg hsum hinv]

theorem small_totient (B k : ℕ) : ∃ m : ℕ, 0 < m ∧ Odd m ∧
    (∀ p, p.Prime → p ∣ m → B < p) ∧ k*m.totient < m := by
  obtain ⟨S,hS,hSum⟩ := prime_tail (max B 2) (2*k)
  let m := ∏ p∈S, p
  have hpr : ∀ p∈S, p.Prime := fun p hp => (hS p hp).1
  have hpos : 0 < m := Finset.prod_pos (fun i hi => (hpr i hi).pos)
  have hlarge {p : ℕ} (hp : p.Prime) (h : p ∣ m) : max B 2 < p := by
    obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hEq := (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hdq
    exact hEq ▸ (hS q hq).2
  refine ⟨m,hpos,?_,fun p hp h => by have := hlarge hp h; omega,?_⟩
  · apply Nat.not_even_iff_odd.mp
    intro he
    have := hlarge Nat.prime_two (even_iff_two_dvd.mp he)
    omega
  · have hsum' : (k:ℝ) ≤ ∑ p∈S,(1:ℝ)/p := by push_cast at hSum; linarith
    have hlt : (k:ℝ) < ∏ p∈S, (1+1/(p:ℝ)) := by
      exact (by linarith : (k:ℝ) < 1+∑ p∈S,(1:ℝ)/p).trans_le (one_add_sum_le_product S)
    have hprod : (∏ p∈S, (1+1/(p:ℝ)))*(∏ p∈S, ((p-1:ℕ):ℝ)) ≤ ∏ p∈S, (p:ℝ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro p hp; positivity
      · intro p hp
        have hp1 := (hpr p hp).one_lt
        rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
        field_simp
        nlinarith
    have hφ : (0:ℝ)<∏ p∈S, ((p-1:ℕ):ℝ) := Finset.prod_pos (fun p hp => by
      have hh := (hpr p hp).one_lt
      exact_mod_cast (by omega : 0 < p-1))
    have hbound := (mul_lt_mul_of_pos_right hlt hφ).trans_le hprod
    dsimp only [m]
    rw [totient_product S hpr]
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    exact hbound

theorem lift_exponent {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : m.Coprime d) :
    ∃ u : ℕ, 0 < u ∧ u ≡ 1 [MOD m] ∧ d ∣ u := by
  let a := Nat.chineseRemainder hcop 1 0
  refine ⟨(a:ℕ)+m*d,by have := Nat.mul_pos hm hd; omega,?_,?_⟩
  · exact ((Nat.add_modEq_left_iff.mpr (dvd_mul_right m d)).trans a.property.1)
  · exact dvd_add (Nat.modEq_zero_iff_dvd.mp a.property.2) (dvd_mul_left d m)

theorem preserve_shape {A i b e j u v : ℕ} (hA : A=i*b^e) (hu : 0 < u)
    (heU : u ≡ 1 [MOD e]) (heV : e ∣ v) :
    ∃ B : ℕ, A^u*j^v = i*B^e := by
  have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ u)).mp heU.symm
  obtain ⟨a,ha⟩ := hd
  obtain ⟨c,hc⟩ := heV
  have hU : u = e*a+1 := by omega
  refine ⟨b*A^a*j^c,?_⟩
  rw [hU,hc,pow_succ,mul_comm e a,mul_comm e c,pow_mul,pow_mul,mul_pow,mul_pow]
  nlinarith only [congrArg (fun x : ℕ => x*(A^a)^e*(j^c)^e) hA]

/-- A common coefficient A and degree D write each A*t^D+i as i times
one plus an odd power. The chosen exponents have arbitrarily small totient ratios. -/
theorem common_exponents (w k : ℕ) : ∃ A D : ℕ, 0 < A ∧ 0 < D ∧
    ∀ i, 0 < i → i ≤ w → ∃ d b : ℕ, 0 < d ∧ Odd d ∧ d ∣ D ∧ k*d.totient < d ∧ A=i*b^d := by
  induction w with
  | zero => exact ⟨1,1,by decide,by decide,by intros; omega⟩
  | succ w ih =>
    obtain ⟨A,D,hA,hD,hprev⟩ := ih
    obtain ⟨d,hd,hodd,hlarge,hratio⟩ := small_totient D k
    have hcop : D.Coprime d := by
      by_contra h
      obtain ⟨p,hp,hpD,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have := Nat.le_of_dvd hD hpD
      have := hlarge p hp hpd
      omega
    obtain ⟨u,hu,huOld,huNew⟩ := lift_exponent hD hd hcop
    obtain ⟨v,hv,hvNew,hvOld⟩ := lift_exponent hd hD hcop.symm
    let j := w+1
    have hj : 0 < j := by dsimp [j]; omega
    refine ⟨A^u*j^v,D*d,Nat.mul_pos (pow_pos hA _) (pow_pos hj _),
      Nat.mul_pos hD hd,?_⟩
    intro i hi him
    by_cases h : i ≤ w
    · obtain ⟨e,b,he,heo,hed,her,hshape⟩ := hprev i hi h
      obtain ⟨b',hb'⟩ := preserve_shape hshape hu (huOld.of_dvd hed) (hed.trans hvOld)
      exact ⟨e,b',he,heo,hed.trans (dvd_mul_right D d),her,hb'⟩
    · have hij : i=j := by dsimp [j]; omega
      subst i
      obtain ⟨b,hb⟩ := preserve_shape (j:=A) (b:=1) (show j=j*1^d by simp) hv hvNew huNew
      exact ⟨d,b,hd,hodd,dvd_mul_left d D,hratio,(mul_comm ..).trans hb⟩

end OMA.SmoothParameters

#print axioms OMA.SmoothParameters.common_exponents
