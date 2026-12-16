module

public import Family
public import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

/-! Products use disjoint blocks. Every realizable global reply is live for
the corresponding projected learner. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d e n m a c leftCost rightCost : ℕ} {X Y : Type}

def fore (b : Path (d+e)) : Path d := fun i => b (Fin.castAdd e i)
def aft (b : Path (d+e)) : Path e := fun i => b (Fin.natAdd d i)

def join (F : Path d → X → Bool) (G : Path e → Y → Bool) (b : Path (d+e)) : X ⊕ Y → Bool
  | .inl x => F (fore b) x
  | .inr y => G (aft b) y

theorem tracks_join {F : Path d → X → Bool} {G : Path e → Y → Bool}
    (left : Tracks F) (right : Tracks G) : Tracks (join F G) := by
  obtain ⟨Q,hq,cq⟩ := left
  obtain ⟨P,hp,cp⟩ := right
  let W : Path (d+e) → Fin (d+e) → X ⊕ Y := fun b =>
    Fin.addCases (motive := fun _ => X ⊕ Y)
      (fun i => Sum.inl (Q (fore b) i)) (fun j => Sum.inr (P (aft b) j))
  refine ⟨W, ?_, ?_⟩
  · intro b i
    cases i using Fin.addCases with
    | left i =>
      unfold W
      rw [Fin.addCases_left]
      exact hq (fore b) i
    | right j =>
      unfold W
      rw [Fin.addCases_right]
      exact hp (aft b) j
  · intro b c i
    cases i using Fin.addCases with
    | left i =>
      intro same
      unfold W
      rw [Fin.addCases_left, Fin.addCases_left]
      exact congrArg Sum.inl (cq _ _ i (fun j hj => same (Fin.castAdd e j) hj))
    | right i =>
      intro same
      unfold W
      rw [Fin.addCases_right, Fin.addCases_right]
      exact congrArg Sum.inr (cp _ _ i
        (fun j hj => same (Fin.natAdd d j) (Nat.add_lt_add_left hj d)))

def takeL : X ⊕ Y → Option X
  | .inl x => some x
  | .inr _ => none
def takeR : X ⊕ Y → Option Y
  | .inl _ => none
  | .inr y => some y

theorem play_join {F : Path d → X → Bool} {G : Path e → Y → Bool}
    (xs : List (X ⊕ Y)) (V : Finset (Path (d+e))) (L : Finset (Path d)) (R : Finset (Path e))
    (l : ∀ b ∈ V, fore b ∈ L) (r : ∀ b ∈ V, aft b ∈ R)
    (hL : Can F a (xs.filterMap takeL) L leftCost)
    (hR : Can G c (xs.filterMap takeR) R rightCost) :
    Can (join F G) (a+c) xs V (leftCost+rightCost) := by
  induction xs generalizing V L R leftCost rightCost with
  | nil => exact Nat.add_le_add hL hR
  | cons x xs ih =>
    rw [Can]
    cases x with
    | inl x =>
      change Can F a (x :: xs.filterMap takeL) L leftCost at hL
      rw [Can] at hL
      obtain ⟨g,hg⟩ := hL
      refine ⟨g, ?_⟩
      intro y live
      have proj : ∀ b ∈ fire (join F G) V (.inl x) y, fore b ∈ fire F L x y := by
        intro b hb
        obtain ⟨vb,hit⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨l _ vb, hit⟩
      obtain ⟨b,hb⟩ := live
      rw [Nat.add_right_comm leftCost rightCost]
      exact ih _ _ R proj (fun z hz => r z (mem_filter.mp hz).1)
        (hg y ⟨_, proj _ hb⟩) hR
    | inr x =>
      change Can G c (x :: xs.filterMap takeR) R rightCost at hR
      rw [Can] at hR
      obtain ⟨g,hg⟩ := hR
      refine ⟨g, ?_⟩
      intro y live
      have proj : ∀ b ∈ fire (join F G) V (.inr x) y, aft b ∈ fire G R x y := by
        intro b hb
        obtain ⟨vb,hit⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨r _ vb, hit⟩
      obtain ⟨b,hb⟩ := live
      rw [Nat.add_assoc leftCost rightCost]
      exact ih _ L _ (fun z hz => l z (mem_filter.mp hz).1) proj
        hL (hg y ⟨_, proj _ hb⟩)

theorem combine (hf : Good d n a) (hg : Good e m c) :
    Good (d+e) (n+m) (a+c) := by
  obtain ⟨X,insX,xn,F,tf,pf⟩ := hf
  obtain ⟨Y,insY,yn,G,tg,pg⟩ := hg
  refine ⟨X ⊕ Y,inferInstance,?_,join F G,tracks_join tf tg,?_⟩
  · rw [Fintype.card_sum,xn,yn]
  · intro xs
    exact play_join xs univ univ univ (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (pf _) (pg _)

end Compressed
