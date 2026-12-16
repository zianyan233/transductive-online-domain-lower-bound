module

public import Universal
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

/-! An extremum over designs, not an upper bound for each design.  The final
inequalities use exact integer endpoints for both logarithm and square root. -/

@[expose] public section
namespace Compressed

open scoped Classical
variable {d N : ℕ}

def Attains (d N u : ℕ) : Prop :=
  ∃ (X : Type) (inst : Fintype X), @Fintype.card X inst = N ∧
    ∃ H : Class X, Tree H d ∧ (∀ e, Tree H e → e ≤ d) ∧
      ∀ xs, Strategy u xs H 0

theorem optimum (room : d ≤ N) (pos : 0 < d) :
    ∃ u, Attains d N u ∧ (∀ v, Attains d N v → u ≤ v) ∧
      d ≤ 8*u^2 ∧ d ≤ 8*Nat.log 2 (1+N/d)*u ∧
      u * min (Nat.sqrt d+1) (Nat.log 2 (1+N/d)+1) ≤ 728*d := by
  obtain ⟨X,inst,sz,H,v,tree,dim,play,bound⟩ := upper_any room
  have ok : Attains d N v := ⟨X,inst,sz,H,tree,dim,play⟩
  have ex : ∃ w, Attains d N w := ⟨v,ok⟩
  let u := Nat.find ex
  have sol : Attains d N u := Nat.find_spec ex
  have least : ∀ w, Attains d N w → u ≤ w := fun _ hw => Nat.find_min' ex hw
  refine ⟨u,sol,least,?_⟩
  obtain ⟨Y,fY,card,G,gt,_,run⟩ := sol
  obtain ⟨sq,code⟩ := @lower_any _ _ _ fY G gt pos run
  rw [card] at code
  have up : 0 < u := by
    by_contra bad
    have zero : u = 0 := by omega
    rw [zero,Nat.mul_zero] at sq
    omega
  have lp : 0 < Nat.log 2 (1+N/d) := by
    have enough := Nat.div_pos room pos
    exact Nat.log_pos (by decide) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [Nat.pow_two,←Nat.mul_assoc]
    exact sq.trans (Nat.mul_le_mul_right _ (by omega))
  · exact code.trans (Nat.mul_le_mul_right _ (by omega))
  · have price : min (Nat.sqrt d+1) (Nat.log 2 (1+N/d)+1) ≤ 14*max 1 (scale d N) := by
      unfold scale
      omega
    calc
      _ ≤ v*(14*max 1 (scale d N)) := Nat.mul_le_mul (least v ok) price
      _ = 14*(v*max 1 (scale d N)) := Nat.mul_left_comm _ _ _
      _ ≤ 14*(52*d) := Nat.mul_le_mul_left _ bound
      _ = 728*d := (Nat.mul_assoc 14 52 d).symm

end Compressed
