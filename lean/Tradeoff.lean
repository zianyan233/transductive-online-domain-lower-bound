module

public import Frontier
public import Lower
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The all-parameter tradeoff. A height-d shattered subclass can always be
chosen with one hypothesis per binary string. The only conversions left for
the reader are from integer logarithms and square roots to real ones. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d N u : ℕ} {X : Type} {F : Path d → X → Bool}

theorem balanced_lower (tree : Tracks F) (play : ∀ xs, Can F u xs univ 0) :
    d ≤ 2*(u+3)*u := by
  let m := 2^(u+2)
  have mp : 0 < m := Nat.two_pow_pos _
  have den : m+1 ≤ 2^(u+3) := by
    have eq : 2^(u+3) = m*2 := Nat.pow_succ _ _
    omega
  obtain ⟨t,time,charge⟩ := layer_charge (by omega : 1 < m+1) tree play
  rw [Nat.add_sub_cancel] at charge
  have size : 2*2^(u+1) ≤ m := by
    unfold m
    rw [Nat.pow_succ 2 (u+1), Nat.mul_comm]
  have len : 2*t ≤ 2^(u+1)*d := by
    rw [Nat.pow_succ]
    exact (Nat.mul_le_mul_left _ time).trans_eq (by ac_rfl)
  have ratio := ratio_small mp size len
  have sq := Nat.pow_le_pow_left charge 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul 2 d 2,←Nat.pow_mul m t 2,
    ←Nat.pow_mul (m+1) u 2,←Nat.pow_mul (m+1) t 2,Nat.mul_comm t 2] at sq
  have both := sq.trans (Nat.mul_le_mul (Nat.pow_le_pow_left den (u*2)) ratio)
  have compare : 2^(d*2) ≤ (2^(u+3))^(u*2)*2^d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^(2*t) from Nat.pow_pos mp)
    exact both.trans_eq (Nat.mul_assoc _ _ _).symm
  rw [←Nat.pow_mul,←Nat.pow_add] at compare
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp compare
  have eq : (u+3)*(u*2) = 2*(u+3)*u := by ac_rfl
  omega

theorem universal_lower (g : Good d N u) (dp : 0 < d) :
    d ≤ 2*(u+3)*u ∧ d ≤ 2*(Nat.log 2 (1+N/d)+3)*u := by
  refine ⟨?_, coding_log g dp⟩
  obtain ⟨_,_,_,_,tree,play⟩ := g
  exact balanced_lower tree play

theorem integer_tradeoff (room : d ≤ N) (dp : 0 < d) :
    (∀ u, Good d N u → d ≤ 2*(u+3)*u ∧ d ≤ 2*(Nat.log 2 (1+N/d)+3)*u) ∧
    ∃ (X : Type) (inst : Fintype X), @Fintype.card X inst = N ∧
      ∃ (F : Path d → X → Bool) (a : ℕ),
        Function.Injective F ∧ Shatters F d ∧ (∀ e, Shatters F e → e ≤ d) ∧
        (∀ xs, Can F a xs univ 0) ∧ a * max 1 (scale d N) ≤ 52*d :=
  ⟨fun _ g => universal_lower g dp,exact_upper room⟩

end Compressed
