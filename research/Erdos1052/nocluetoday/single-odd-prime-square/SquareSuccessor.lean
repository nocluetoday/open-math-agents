import Mathlib

/-! A return to the repeated prime from the factors of z²+1 forces a Mersenne base.
The list records the multipliers along the path in reverse chronological order. -/
namespace SquareSuccessor

def multiplier : List ℕ → ℕ
  | [] => 1
  | k :: ks => k * multiplier ks

def offset : List ℕ → ℕ
  | [] => 0
  | k :: ks => k * offset ks + 1

theorem offset_lt {ks : List ℕ} (h : ∀ k ∈ ks, 2 ≤ k) : offset ks < multiplier ks := by
  induction ks with
  | nil => decide
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [offset,multiplier]
    nlinarith [Nat.mul_le_mul_left k (Nat.succ_le_of_lt ht)]

theorem exact_gap {ks : List ℕ} (h : ∀ k ∈ ks, 2 ≤ k)
    (tight : offset ks + 1 = multiplier ks) : multiplier ks = 2 ^ ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    have hks : ∀ x ∈ ks, 2 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ht := offset_lt hks
    simp only [offset,multiplier] at tight
    have kle : k ≤ 2 := by nlinarith [Nat.mul_le_mul_left k (Nat.succ_le_of_lt ht)]
    have keq : k=2 := by omega
    subst k
    have tail : offset ks + 1 = multiplier ks := by omega
    simp [multiplier,ih hks tail,pow_succ,Nat.mul_comm]

theorem exact_gap_all {ks : List ℕ} (h : ∀ k ∈ ks, 2 ≤ k)
    (tight : offset ks + 1 = multiplier ks) : ∀ k ∈ ks, k=2 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    have hks : ∀ x ∈ ks, 2 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ht := offset_lt hks
    simp only [offset,multiplier] at tight
    have kle : k ≤ 2 := by nlinarith [Nat.mul_le_mul_left k (Nat.succ_le_of_lt ht)]
    have keq : k=2 := by omega
    subst k
    have tail : offset ks + 1 = multiplier ks := by omega
    intro x hx
    exact (List.mem_cons.mp hx).elim id (ih hks tail x)

theorem even_cofactor_rigidity {z p t a b : ℕ} (hz : 3 ≤ z) (ht : 2 ≤ t)
    (hb : b < a) (path : p + b = a*z) (factor : t*p=z^2+1) :
    t=2 ∧ 2*a=z+1 ∧ b+1=a := by
  have balance : z*(t*a) = z*z + (1+t*b) := by
    calc
      z*(t*a) = t*(a*z) := by ring
      _ = t*p+t*b := by rw [← path,Nat.mul_add]
      _ = z*z+(1+t*b) := by rw [factor]; ring
  have hd : z ∣ 1+t*b := by
    have div : z ∣ z*z+(1+t*b) := balance ▸ dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right (dvd_mul_right z z)).mpr div
  obtain ⟨u,hu⟩ := hd
  have hu0 : 1 ≤ u := by
    cases u with
    | zero => simp only [Nat.mul_zero] at hu; omega
    | succ u => omega
  have cancel : t*a = z+u := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<z)
    rw [balance,hu,Nat.mul_add]
  have mass : z*u+t ≤ z+u+1 := by
    nlinarith [Nat.mul_le_mul_left t (Nat.succ_le_of_lt hb)]
  have hu1 : u=1 := by
    by_contra! hu1
    have hu2 : 2 ≤ u := by omega
    nlinarith [Nat.mul_le_mul (show 2 ≤ z-1 by omega) (show 1 ≤ u-1 by omega),
      Nat.sub_add_cancel (show 1≤z by omega), Nat.sub_add_cancel (show 1≤u by omega)]
  subst u
  simp at hu mass cancel
  have ht2 : t=2 := by omega
  subst t
  exact ⟨rfl,cancel,by omega⟩

theorem only_mersenne_return {z p t : ℕ} {ks : List ℕ} (hz : 3 ≤ z) (ht : 2 ≤ t)
    (h : ∀ k ∈ ks, 2 ≤ k) (path : p + offset ks = multiplier ks*z)
    (factor : t*p=z^2+1) : t=2 ∧ z+1=2^(ks.length+1) := by
  obtain ⟨e,v,u⟩ := even_cofactor_rigidity hz ht (offset_lt h) path factor
  rw [exact_gap h u] at v
  exact ⟨e,by rw [← v,pow_succ,Nat.mul_comm]⟩

inductive Linked (z : ℕ) : List ℕ → ℕ → Prop where
  | start : Linked z [] z
  | step {ks : List ℕ} {p q k : ℕ} (earlier : Linked z ks p)
      (size : 2 ≤ k) (edge : q+1=k*p) : Linked z (k::ks) q

theorem Linked.description {z p : ℕ} {ks : List ℕ} (chain : Linked z ks p) :
    (∀ k ∈ ks, 2 ≤ k) ∧ p + offset ks = multiplier ks * z := by
  induction chain with
  | start => simp [offset,multiplier]
  | @step ks p q k earlier size edge ih =>
    refine ⟨?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact size
      · exact ih.1 _ hx
    · simp only [offset,multiplier]
      calc
        q + (k * offset ks + 1) = (q+1)+k*offset ks := by omega
        _ = k*(p+offset ks) := by rw [edge,Nat.mul_add]
        _ = k*multiplier ks*z := by rw [ih.2]; ring

theorem return_all_two {z p t : ℕ} {ks : List ℕ} (hz : 3 ≤ z)
    (chain : Linked z ks p) (ht : 2 ≤ t) (factor : t*p=z^2+1) : ∀ k ∈ ks, k=2 := by
  obtain ⟨h,path⟩ := chain.description
  obtain ⟨_,_,tight⟩ := even_cofactor_rigidity hz ht (offset_lt h) path factor
  exact exact_gap_all h tight

theorem no_return_one_mod_four {z p t : ℕ} {ks : List ℕ} (hz : 3 ≤ z)
    (hmod : z%4=1) (chain : Linked z ks p) (ht : 2 ≤ t) (factor : t*p=z^2+1) :
    False := by
  obtain ⟨h,path⟩ := chain.description
  obtain ⟨_,eqn⟩ := only_mersenne_return hz ht h path factor
  cases ks with
  | nil => simp at eqn; omega
  | cons k ks =>
    simp only [List.length_cons, pow_succ] at eqn
    omega

#print axioms only_mersenne_return
#print axioms no_return_one_mod_four
end SquareSuccessor
