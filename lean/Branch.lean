module

public import Family
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Layered version of the balanced-split adversary. A frontier protects
one continuation against every possible future announcement, without
committing to a particular learner. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d u m a s t : ℕ} {X : Type} {F : Path d → X → Bool}

theorem budget_mono (xs : List X) (V : Finset (Path d)) (win : Can F u xs V a)
    (low : s ≤ a) : Can F u xs V s := by
  induction xs generalizing V a s with
  | nil => exact low.trans win
  | cons x xs ih =>
    rw [Can] at win ⊢
    obtain ⟨g,hg⟩ := win
    exact ⟨g,fun y non => ih _ (hg y non) (Nat.add_le_add_right low _)⟩

theorem budget_sound (xs : List X) (V : Finset (Path d)) (non : V.Nonempty)
    (win : Can F u xs V a) : a ≤ u := by
  induction xs generalizing V a with
  | nil => exact win
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := non
    rw [Can] at win
    obtain ⟨g,hg⟩ := win
    have live : (fire F V x (F b x)).Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
    exact (Nat.le_add_right _ _).trans (ih _ live (hg _ live))

abbrev Branch (d : ℕ) := Finset (Path d) × ℕ

def coins (u : ℕ) (v : Branch d) := 2^(u-v.2)

def expense (u : ℕ) (L : List (Branch d)) := (L.map (coins u)).sum

def solvent (u m t : ℕ) (v : Branch d) : Prop :=
  v.1.Nonempty ∧ v.2 ≤ u ∧ 2^d * (m-1)^t ≤ v.1.card * m^v.2 * m^t

def child (F : Path d → X → Bool) (v : Branch d) (x : X) (y : Bool) (c : ℕ) :
    Branch d := (fire F v.1 x y, v.2+c)

def Desc (F : Path d → X → Bool) (xs : List X) (v w : Branch d) : Prop :=
  w.1 ⊆ v.1 ∧ ∀ x ∈ xs, ∀ b ∈ w.1, ∀ c ∈ w.1, F b x = F c x

theorem descended (v : Branch d) (x : X) (y : Bool) (c : ℕ) :
    Desc F [x] v (child F v x y c) := by
  refine ⟨filter_subset _ _,?_⟩
  intro z hz b hb a ha
  have h : z = x := List.mem_singleton.mp hz
  subst z
  exact (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm

theorem funded {v : Branch d} {x : X} {y : Bool} {c : ℕ}
    (prev : solvent u m t v) (mp : 1 < m) (safe : v.2+c ≤ u)
    (cost : v.1.card*(m-1) ≤ (fire F v.1 x y).card*m^c*m) :
    solvent u m (t+1) (child F v x y c) := by
  have pos : 0 < v.1.card*(m-1) := Nat.mul_pos (card_pos.mpr prev.1) (by omega)
  have live : (fire F v.1 x y).Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,zero_mul,zero_mul] at cost
    omega
  refine ⟨live,safe,?_⟩
  change 2^d * (m-1)^(t+1) ≤ (fire F v.1 x y).card * m^(v.2+c) * m^(t+1)
  rw [Nat.pow_succ,Nat.pow_add m v.2,Nat.pow_succ m t,←Nat.mul_assoc]
  calc
    _ ≤ v.1.card * m^v.2 * m^t*(m-1) := Nat.mul_le_mul_right _ prev.2.2
    _ = (v.1.card*(m-1))*(m^v.2*m^t) := by ac_rfl
    _ ≤ ((fire F v.1 x y).card*m^c*m)*(m^v.2*m^t) := Nat.mul_le_mul_right _ cost
    _ = _ := by ac_rfl

def Replaces (F : Path d → X → Bool) (u m t : ℕ) (v : Branch d) (x : X)
    (L : List (Branch d)) : Prop :=
  (∀ w ∈ L, solvent u m (t+1) w ∧ Desc F [x] v w) ∧ expense u L ≤ coins u v ∧
  ∀ xs, Can F u (x :: xs) v.1 v.2 → ∃ w ∈ L, Can F u xs w.1 w.2

theorem majority_step {v : Branch d} (mp : 1 < m) (prev : solvent u m t v)
    (x : X) (y : Bool) (large : v.1.card*(m-1) ≤ (fire F v.1 x y).card*m) :
    Replaces F u m t v x [child F v x y 0] := by
  have solv : solvent u m (t+1) (child F v x y 0) :=
    funded prev mp prev.2.1 (by simpa using large)
  refine ⟨?_,?_,?_⟩
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact ⟨solv,descended _ _ _ _⟩
  · simp [expense,coins,child]
  · intro xs win
    rw [Can] at win
    obtain ⟨g,hg⟩ := win
    exact ⟨_,List.mem_singleton_self _,budget_mono xs _ (hg y solv.1) (Nat.le_add_right _ _)⟩

theorem split_step {v : Branch d} (mp : 1 < m) (prev : solvent u m t v)
    (x : X) (balanced : ∀ y : Bool, v.1.card ≤ (fire F v.1 x y).card*m) :
    ∃ L, Replaces F u m t v x L := by
  have forced : ∀ xs, Can F u (x :: xs) v.1 v.2 →
      ∃ y : Bool, v.2+1 ≤ u ∧ Can F u xs (fire F v.1 x y) (v.2+1) := by
    intro xs win
    rw [Can] at win
    obtain ⟨g,hg⟩ := win
    have live : (fire F v.1 x (!g)).Nonempty := by
      have b := balanced (!g)
      have p := card_pos.mpr prev.1
      by_contra bad
      rw [not_nonempty_iff_eq_empty.mp bad,card_empty,zero_mul] at b
      omega
    have w := hg _ live
    rw [loss,if_neg (show g ≠ !g by cases g <;> decide)] at w
    exact ⟨_,budget_sound _ _ live w,w⟩
  by_cases ok : v.2+1 ≤ u
  · let B := fun y => child F v x y 1
    have good : ∀ y, solvent u m (t+1) (B y) ∧ Desc F [x] v (B y) := by
      intro y
      refine ⟨funded prev mp ok ?_,descended _ _ _ _⟩
      rw [Nat.pow_one]
      exact Nat.mul_le_mul (balanced _) (Nat.sub_le _ _)
    refine ⟨[B true, B false],?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with hw|hw
      · exact hw.symm ▸ good true
      · exact (List.mem_singleton.mp hw).symm ▸ good false
    · have eq : u-v.2 = u-(v.2+1)+1 := by omega
      simp only [expense,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,coins,B,child]
      rw [eq,Nat.pow_succ]
      omega
    · intro xs win
      obtain ⟨y,_,rest⟩ := forced xs win
      exact ⟨B y,by cases y <;> simp,rest⟩
  · refine ⟨[],?_,?_,?_⟩
    · simp
    · simp [expense]
    · intro xs win
      obtain ⟨_,impossible,_⟩ := forced xs win
      exact (ok impossible).elim

theorem dispatch {v : Branch d} (mp : 1 < m) (prev : solvent u m t v)
    (x : X) : ∃ L, Replaces F u m t v x L := by
  by_cases balanced : ∀ y : Bool, v.1.card ≤ (fire F v.1 x y).card*m
  · exact split_step mp prev x balanced
  · obtain ⟨y,hy⟩ := not_forall.mp balanced
    have sum : (fire F v.1 x y).card + (fire F v.1 x (!y)).card = v.1.card := by
      have eq : fire F v.1 x (!y) = v.1.filter (fun b => ¬ F b x = y) := by
        unfold fire
        apply filter_congr
        intro b _
        cases y <;> cases F b x <;> decide
      rw [eq]
      exact card_filter_add_card_filter_not (s := v.1) (fun b => F b x = y)
    have eq := congrArg (fun n => n*m) sum
    change ((fire F v.1 x y).card + (fire F v.1 x (!y)).card)*m = v.1.card*m at eq
    rw [Nat.add_mul] at eq
    refine ⟨_,majority_step mp prev x (!y) ?_⟩
    rw [Nat.mul_sub,Nat.mul_one]
    omega

end Compressed
