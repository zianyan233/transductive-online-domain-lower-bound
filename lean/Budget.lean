module

public import Product
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Integer, all-parameter version of the upper bound. No real rounding,
hash, noise, game, or divisibility hypothesis remains on the construction. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d k n N m : ℕ}

theorem zero_padding (n : ℕ) : Good 0 n 0 := by
  let F : Path 0 → Fin n → Bool := fun _ _ => false
  refine ⟨Fin n,inferInstance,Fintype.card_fin _, F, ⟨fun _ i => Fin.elim0 i,?_,?_⟩,?_⟩
  · intro _ i
    exact Fin.elim0 i
  · intro _ _ i
    exact Fin.elim0 i
  · intro xs
    induction xs with
    | nil => exact le_refl _
    | cons x xs ih =>
      rw [Can]
      refine ⟨false, ?_⟩
      intro y hy
      obtain ⟨b,hb⟩ := hy
      have hy : false = y := (mem_filter.mp hb).2
      subst y
      have eq : fire F univ x false = univ := filter_true_of_mem (fun _ _ => rfl)
      rw [eq]
      exact ih

theorem pad (g : Good d n m) (room : n ≤ N) : Good d N m := by
  have p := combine g (zero_padding (N-n))
  rw [Nat.add_sub_of_le room] at p
  exact p

theorem cube (d : ℕ) : Good d d d := by
  let F : Labels d 1 := fun b => univ.filter fun x => b x.1 = true
  refine ⟨Fin d,inferInstance,Fintype.card_fin _,id,⟨fun _ i => i,fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩,?_⟩
  intro xs
  refine pull_game (F := F) id id (fun x => (x,0)) ?_ xs univ univ
    (fun _ _ => mem_univ _) ?_
  · intro b x
    simp [F]
  · apply halving _ univ ⟨fun _ => false,mem_univ _⟩
    simp [Path]

theorem blocks (large : 16 ≤ k) (d : ℕ) :
    ∃ a, Good d (d*2^(6*k)) a ∧ a*k ≤ 26*(d+k*k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases small : d ≤ k*k
    · refine ⟨26*k,shorten large small,?_⟩
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · have kp : 0 < k*k := Nat.mul_pos (by omega) (by omega)
      obtain ⟨m,g,lim⟩ := ih (d-k*k) (by omega)
      have eq : k*k + (d-k*k) = d := by omega
      have full := combine (shorten large (le_refl (k*k))) g
      rw [← Nat.add_mul,eq] at full
      refine ⟨26*k+m,full,?_⟩
      rw [Nat.add_mul,Nat.mul_assoc]
      omega

theorem by_scale (large : 16 ≤ k) (small : k*k ≤ d) (room : d*2^(6*k) ≤ N) :
    ∃ a, Good d N a ∧ a*k ≤ 52*d := by
  obtain ⟨a,g,lim⟩ := blocks large d
  exact ⟨a,pad g room,by omega⟩

def scale (d N : ℕ) : ℕ := min (Nat.sqrt d) (Nat.log 2 (1+N/d) / 7)

theorem scale_room (large : 16 ≤ scale d N) :
    scale d N * scale d N ≤ d ∧ d * 2^(6*scale d N) ≤ N := by
  refine ⟨Nat.le_sqrt.mp (min_le_left _ _),?_⟩
  have low : scale d N ≤ Nat.log 2 (1+N/d) / 7 := min_le_right _ _
  have exp : 7*scale d N ≤ Nat.log 2 (1+N/d) := by omega
  have nz : 1+N/d ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide) _)
  have power := Nat.pow_le_of_le_log nz exp
  have lt : 2^(6*scale d N) < 2^(7*scale d N) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have room : 2^(6*scale d N) ≤ N/d := by omega
  exact (Nat.mul_le_mul_left d room).trans (Nat.mul_div_le N d)

theorem all_upper (room : d ≤ N) :
    ∃ a, Good d N a ∧ a * max 1 (scale d N) ≤ 52*d := by
  by_cases large : 16 ≤ scale d N
  · obtain ⟨small,fit⟩ := scale_room large
    rw [max_eq_right (by omega : 1 ≤ scale d N)]
    exact by_scale large small fit
  · refine ⟨d,pad (cube d) room,?_⟩
    rw [Nat.mul_comm d]
    exact Nat.mul_le_mul_right _ (by omega)

theorem exact_upper (room : d ≤ N) :
    ∃ (X : Type) (inst : Fintype X), @Fintype.card X inst = N ∧
      ∃ (F : Path d → X → Bool) (a : ℕ),
        Function.Injective F ∧ Shatters F d ∧ (∀ e, Shatters F e → e ≤ d) ∧
        (∀ xs, Can F a xs univ 0) ∧ a * max 1 (scale d N) ≤ 52*d := by
  obtain ⟨a,⟨X,inst,sz,F,tree,plays⟩,bound⟩ := all_upper room
  obtain ⟨inj,exactD,upper⟩ := dimension_exact tree
  exact ⟨X,inst,sz,F,a,inj,exactD,upper,plays,bound⟩

end Compressed
