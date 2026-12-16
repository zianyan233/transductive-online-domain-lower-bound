module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-! Integer counting on finite function spaces. A rectangle is an event
that restricts n distinct coordinates to at most a values each. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

variable {X A W : Type} [Fintype X] [Fintype A] [Fintype W]
variable {a n : ℕ}

def Rectangle (U : Finset (X → A)) (n a : ℕ) : Prop :=
  ∃ J : Finset X, J.card = n ∧ ∃ L : X → Finset A,
    (∀ x ∈ J, (L x).card ≤ a) ∧ (∀ f ∈ U, ∀ x ∈ J, f x ∈ L x)

theorem cylinder_count [DecidableEq X] {U : Finset (X → A)} (h : Rectangle U n a) :
    U.card * Fintype.card A ^ n ≤ Fintype.card (X → A) * a^n := by
  obtain ⟨J, size, L, bound, restrict⟩ := h
  let G := fun x => if x ∈ J then L x else univ
  have sub : U ⊆ Fintype.piFinset G := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro x
    by_cases hx : x ∈ J
    · simpa only [G, if_pos hx] using restrict f hf x hx
    · simpa only [G, if_neg hx] using mem_univ (f x)
  have small := card_le_card sub
  rw [Fintype.card_piFinset, ←prod_sdiff (subset_univ J)] at small
  have outside : ∏ x ∈ univ \ J, (G x).card ≤ Fintype.card A ^ (univ \ J).card := by
    exact prod_le_pow_card _ _ _ fun x _ => card_le_univ _
  have inside : ∏ x ∈ J, (G x).card ≤ a^J.card := by
    apply prod_le_pow_card
    intro x hx
    simpa only [G, if_pos hx] using bound x hx
  subst n
  rw [Fintype.card_fun]
  calc
    _ ≤ (Fintype.card A ^ (univ \ J).card * a^J.card) * Fintype.card A ^ J.card :=
        Nat.mul_le_mul_right _ (small.trans (Nat.mul_le_mul outside inside))
    _ = (Fintype.card A ^ (univ \ J).card * Fintype.card A ^ J.card)*a^J.card := by ac_rfl
    _ = _ := by rw [←Nat.pow_add, card_sdiff_add_card_eq_card (subset_univ J), card_univ]

theorem union_count [DecidableEq X] {U : Finset (X → A)} (events : W → Finset (X → A))
    (pos : 0 < Fintype.card A)
    (included : ∀ f ∈ U, ∃ w, f ∈ events w)
    (rect : ∀ w, (events w).Nonempty → Rectangle (events w) n a)
    (budget : (4 * Fintype.card W) * a^n ≤ Fintype.card A ^ n) :
    4 * U.card ≤ Fintype.card (X → A) := by
  by_cases hu : U.Nonempty
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨w₀, _⟩ := included f hf
    have wpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
    have sub : U ⊆ univ.biUnion events := by
      intro g hg
      obtain ⟨w, hw⟩ := included g hg
      exact mem_biUnion.mpr ⟨w, mem_univ _, hw⟩
    have bound : ∀ w, 4 * Fintype.card W * (events w).card ≤ Fintype.card (X → A) := by
      intro w
      by_cases hn : (events w).Nonempty
      · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0 < Fintype.card A ^ n)
        calc
          _ = (4*Fintype.card W) * ((events w).card * Fintype.card A^n) := by ac_rfl
          _ ≤ (4*Fintype.card W) * (Fintype.card (X → A) * a^n) :=
            Nat.mul_le_mul_left _ (cylinder_count (rect w hn))
          _ = Fintype.card (X → A) * ((4*Fintype.card W) * a^n) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ budget
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.mul_zero]
        exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ wpos
    calc
      _ = (4 * Fintype.card W) * U.card := by ac_rfl
      _ ≤ (4 * Fintype.card W) * ∑ w, (events w).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ w, 4 * Fintype.card W * (events w).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _ : W, Fintype.card (X → A) := sum_le_sum fun w _ => bound w
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_univ]
  · rw [not_nonempty_iff_eq_empty.mp hu, card_empty, Nat.mul_zero]
    exact Nat.zero_le _

theorem avoid {U : Finset X} (pos : 0 < Fintype.card X)
    (bound : 2*U.card ≤ Fintype.card X) : ∃ x, x ∉ U := by
  have lt : U.card < (univ : Finset X).card := by rw [card_univ]; omega
  obtain ⟨x, _, hn⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨x, hn⟩

theorem choose_distinct {α : Type} {s : Finset α} {r : ℕ} (size : r ≤ s.card) :
    ∃ f : Fin r → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  obtain ⟨t, sub, eq⟩ := exists_subset_card_eq size
  let e := (Finset.equivFinOfCardEq eq).symm
  exact ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h),
    fun i => sub (e i).property⟩

theorem enumerate {α : Type} [DecidableEq α] {s : Finset α} {r : ℕ} (size : s.card = r) :
    ∃ f : Fin r → α, Function.Injective f ∧ univ.image f = s := by
  obtain ⟨f, inj, mem⟩ := choose_distinct size.ge
  refine ⟨f, inj, eq_of_subset_of_card_le ?_ ?_⟩
  · exact image_subset_iff.mpr fun i _ => mem i
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, size]

end Compressed

