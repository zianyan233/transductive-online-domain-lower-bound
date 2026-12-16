module

public import Tradeoff
import Lean.Elab.Tactic.Omega

/-! The final abstraction uses sets of arbitrary binary functions rather than
strings indexing hypotheses. The game, including the quantifier order, is
equivalent to the indexed game for the range of an enumerated family. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d e N u a : ℕ} {X : Type}

abbrev Class (X : Type) := (X → Bool) → Prop

def restrict (H : Class X) (x : X) (y : Bool) : Class X :=
  fun f => H f ∧ f x = y

def Strategy (u : ℕ) : List X → Class X → ℕ → Prop
  | [], _, s => s ≤ u
  | x :: xs, H, s => ∃ g : Bool, ∀ y : Bool, (∃ f, restrict H x y f) →
      Strategy u xs (restrict H x y) (s+loss g y)

def Tree (H : Class X) (d : ℕ) : Prop :=
  ∃ F : Path d → X → Bool, Tracks F ∧ ∀ b, H (F b)

def Present (F : Path d → X → Bool) : Class X := fun f => ∃ b, F b = f

theorem restrict_strategy {F : Path d → X → Bool} {H : Class X}
    (xs : List X) (V : Finset (Path d)) (ok : ∀ b ∈ V, H (F b))
    (s : Strategy u xs H a) : Can F u xs V a := by
  induction xs generalizing H V a with
  | nil => exact s
  | cons x xs ih =>
    rw [Strategy] at s
    rw [Can]
    obtain ⟨g,hg⟩ := s
    refine ⟨g,?_⟩
    intro y non
    have live : ∀ b ∈ fire F V x y, restrict H x y (F b) := by
      intro b hb
      exact ⟨ok b (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
    obtain ⟨b,hb⟩ := non
    exact ih _ live (hg y ⟨F b,live _ hb⟩)

theorem lift_strategy {F : Path d → X → Bool} {H : Class X}
    (xs : List X) (V : Finset (Path d)) (ok : ∀ f, H f → ∃ b ∈ V, F b = f)
    (s : Can F u xs V a) : Strategy u xs H a := by
  induction xs generalizing H V a with
  | nil => exact s
  | cons x xs ih =>
    rw [Can] at s
    rw [Strategy]
    obtain ⟨g,hg⟩ := s
    refine ⟨g,?_⟩
    intro y non
    have live : ∀ f, restrict H x y f → ∃ b ∈ fire F V x y, F b = f := by
      intro f hf
      obtain ⟨b,hb,eq⟩ := ok f hf.1
      exact ⟨b,mem_filter.mpr ⟨hb,eq.symm ▸ hf.2⟩,eq⟩
    obtain ⟨f,hf⟩ := non
    obtain ⟨b,hb,_⟩ := live f hf
    exact ih _ live (hg y ⟨b,hb⟩)

theorem present_tree {F : Path d → X → Bool} (h : Tree (Present F) e) :
    Shatters F e := by
  obtain ⟨G,real,sub⟩ := h
  let f : Path e → Path d := fun b => Classical.choose (sub b)
  have eq : (fun b => F (f b)) = G := funext (fun b => Classical.choose_spec (sub b))
  exact ⟨f,eq.symm ▸ real⟩

theorem lower_any [Fintype X] (H : Class X) (tree : Tree H d) (pos : 0 < d)
    (play : ∀ xs, Strategy u xs H 0) :
    d ≤ 2*(u+3)*u ∧ d ≤ 2*(Nat.log 2 (1+Fintype.card X/d)+3)*u := by
  obtain ⟨F,real,sub⟩ := tree
  have game : Good d (Fintype.card X) u :=
    ⟨X,inferInstance,rfl,F,real,fun xs => restrict_strategy xs _ (fun b _ => sub b) (play xs)⟩
  exact universal_lower game pos

theorem upper_any (room : d ≤ N) :
    ∃ (X : Type) (inst : Fintype X), @Fintype.card X inst = N ∧
      ∃ (H : Class X) (u : ℕ), Tree H d ∧ (∀ e, Tree H e → e ≤ d) ∧
        (∀ xs, Strategy u xs H 0) ∧ u * max 1 (scale d N) ≤ 52*d := by
  obtain ⟨X,inst,sz,F,u,_,shat,bound,play,charge⟩ := exact_upper room
  obtain ⟨sel,tree⟩ := shat
  refine ⟨X,inst,sz,Present F,u,⟨fun b => F (sel b),tree,fun b => ⟨sel b,rfl⟩⟩,
    fun e h => bound e (present_tree h),?_,charge⟩
  intro xs
  refine lift_strategy xs univ ?_ (play xs)
  rintro f ⟨b,h⟩
  exact ⟨b,mem_univ b,h⟩

end Compressed
