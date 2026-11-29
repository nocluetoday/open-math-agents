import FiveArith

/-! Certificate checker for the exponent-five unitary perfect balance.
The open-prime path balance adapts the merged ancestor lemmas and the methods
in PRs 42246, 43638 and 47464. -/

namespace FiveHigh
set_option exponentiation.threshold 600
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Arithmetic used by the finite certificate.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

abbrev comp := FiveArith.comp

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 256 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 256 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 1024 = 1) ∨ ¬ 3^5 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := no_factor hp _

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 243 == 0 && !(X.any fun p => p % 3 == 2 && p % 1024 == 1)


theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases C.root with ⟨r,hr,h3,hm⟩ | hbudget
  · have hn : r ∉ X := by
      intro hin
      have he : (X.any fun p => p % 3 == 2 && p % 1024 == 1) = true :=
        List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
      simp_all
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
    rw [Finset.prod_singleton] at hd
    apply C.led
    have hshift : 3 ∣ r+1 := by omega
    exact (show 3 * 243 ∣ (r+1)*succProd X from
      Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd
  · apply hbudget
    have hsub : X.toFinset ⊆ P := fun q hq => h.1 q (List.mem_toFinset.mp hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) hsub
    rw [succProd_eq h.2.1] at hprod
    exact (Nat.dvd_of_mod_eq_zero hc.1).trans hprod

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 256 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 256 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 256) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 256) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 256 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 256 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 256 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 256 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm256 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩


set_option maxHeartbeats 1500000 in
theorem initial_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 256 ≤ padicValNat 2 n)
    (hc : (512 ∣ padicValNat 2 n) ∨ (padicValNat 2 n % 2 = 1)) :
    ∃ P, Ctx P (padicValNat 2 n) ∧ St P [31,61] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hc ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1+3^5 := by decide
  have h61 := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31 := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by decide)
  have hcase : (∃ r ∈ P, r%3 = 2 ∧ r%1024 = 1) ∨ ¬ 3^5 ∣ ∏ p ∈ P, (p+1) := by
    rcases hc with hbig | hoddm
    · left
      obtain ⟨b,hb⟩ := hbig
      have hm3 : 2^m % 3 = 1 := by
        rw [hb, pow_mul, Nat.pow_mod (2^512) b 3]
        rw [show (2:ℕ)^512 % 3 = 1 by decide, one_pow]
        decide
      obtain ⟨r,hr,hd,hr3⟩ := mod_three_factor (2^m+1) (by omega)
      have hr2 : r ≠ 2 := by
        rintro rfl
        have he : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
      have hrd : r ∣ (2^b)^(2^9)+1 := by
        rw [← pow_mul, Nat.mul_comm b]
        change r ∣ 2^(512*b)+1
        rwa [← hb]
      obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hrd
      norm_num at hk
      exact ⟨r,S2 r hr hr2 (hn3 (by omega)) hd,hr3,by omega⟩
    · right
      intro hd
      apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E (Finset.Subset.rfl)
      change 3 * 3^5 ∣ (2^m+1) * ∏ p ∈ P, (p+1)
      exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hoddm) hd
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      root := hcase
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 1024 == 1

/-- If the last reserved factor would be spent, only a seed-shaped candidate
can enter. Its successor is two modulo four, fixing the exponent of two at one. -/
def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 243 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

theorem seed_power_one {i p w : ℕ} (hi : 1 ≤ i) (hmod : p % 1024 = 1)
    (hpow : p+1 = 2^i*w) : i = 1 := by
  by_contra h
  have hi2 : 2 ≤ i := by omega
  have hd : 4 ∣ 2^i := pow_dvd_pow 2 hi2
  have h4 : 4 ∣ p+1 := hpow ▸ hd.mul_right _
  omega

set_option maxHeartbeats 1200000 in
theorem rootCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) (opens X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · unfold allowedPowers
    split
    · exact mem_powerRange hw0 hi1 hN hU hpw.symm
    · rename_i hclosed
      have hb : X.any seedResidues = false ∧ (3^j * succProd X) % 243 = 0 := by
        simpa only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, not_not] using hclosed
      have hdiv := (Nat.dvd_of_mod_eq_zero hb.2).trans (Nat.mul_dvd_mul_right hjdvd (succProd X))
      have hres : seedResidues p = true := by
        by_contra hn
        have state' : St P X [3] N := ⟨hXP,hXn,hY,hcl⟩
        apply reserve_kill C (incl state' hp hpX)
        change ((p+1)*succProd X % 243 == 0 && !(seedResidues p || X.any seedResidues)) = true
        rw [Bool.not_eq_true] at hn
        simp [Nat.mod_eq_zero_of_dvd hdiv, hb.1, hn]
      have hshape : p % 3 = 2 ∧ p % 1024 = 1 := by
        simpa only [seedResidues, Bool.and_eq_true, beq_iff_eq] using hres
      have hmod := hshape.2
      have hione : i = 1 := seed_power_one hi1 hmod hpw
      have val : 2 * (3^j * d) - 1 = p := by
        rw [hione, pow_one] at hpw
        rw [← hpw, Nat.add_sub_cancel]
      simp [val, hN, hU, hres]

theorem leastCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  apply rootCandidate C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

theorem skip_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply up_kill C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

/-- Children name every possible least new prime. Cut leaves refer to a separately
checked subtree. Each node supplies a numerical cutoff for the geometric tail. -/
inductive RangeCert where
  | cut
  | node (bound : ℕ) (children : List (ℕ × RangeCert))

def rangeCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → RangeCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    lowOkA O S Z U && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => rangeCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem rangeSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, rangeCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [rangeCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U branches =>
      unfold rangeCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact low_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply low_kill C (X := X) (Y := [3]) (N := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩



end FiveHigh

namespace FiveHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)

/-- Every odd prime factor of the successor, apart from three, already lies in X. -/
def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

/-- Prefer a factor outside the prefix. If the chosen edge terminates, all its
possible destinations were already known. -/
theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in
/-- The product along all unexplored paths is controlled individually by the
first admissible root using each still open prime factor. Pure 2,3 roots
share the remaining 3-adic budget. Pure power-of-two successors are sparse. -/
theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ opens X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ (opens X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

#print axioms root_weight_envelope
end FiveHigh

namespace FiveHigh

/-- Minimum of the listed candidates or the right endpoint for an empty class. -/
def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

theorem root_mem {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ possibleRoots X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨rootCandidate C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, skip_false C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

theorem closed_filter {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen (opens X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f (possibleRoots X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member (root_mem C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := possibleRoots X L V
    let O := opens X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ possibleRoots X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f (possibleRoots X L V) := fun f => first_ge (hL.trans hV) hps
  apply root_weight_envelope C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact first_bound_of_root C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply first_bound_of_root C state hq hx hsrc
    simp [closed_filter C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply first_bound_of_root C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [closed_filter C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

end FiveHigh

namespace FiveHigh

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))

set_option exponentiation.threshold 300 in
theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := cut_mass C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(244/243)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    norm_num at hh ⊢
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(244/243)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

#print axioms sharp_kill
end FiveHigh

namespace FiveHigh

def cutOk (X : List ℕ) (L V : ℕ) : Bool := if V = 0 then lowOk X L else sharpOk X L V

theorem cut_kill {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (hs : St P X [3] L) (h : cutOk X L V = true) : False := by
  unfold cutOk at h
  split at h
  · exact low_kill C hs h
  · exact sharp_kill C hs h

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    cutOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, sharpCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact cut_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply cut_kill C (X := X) (L := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩



#print axioms sharpSound
end FiveHigh

#print axioms FiveHigh.sharpSound
#print axioms FiveHigh.initial_cases
