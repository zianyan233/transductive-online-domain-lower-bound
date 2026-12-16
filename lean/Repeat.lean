module

public import Scale
import Lean.Elab.Tactic.Omega

/-! Memoization removes the no-repeat restriction without changing the game. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {h q : ℕ}

def firsts {X : Type} [DecidableEq X] : Finset X → List X → List X
  | _, [] => []
  | U, x :: xs => if x ∈ U then firsts U xs else x :: firsts (insert x U) xs

theorem firsts_props {X : Type} [DecidableEq X] (U : Finset X) (xs : List X) :
    (firsts U xs).Nodup ∧ ∀ x ∈ firsts U xs, x ∉ U := by
  induction xs generalizing U with
  | nil => simp [firsts]
  | cons x xs ih =>
    rw [firsts]
    split
    · exact ih U
    · rename_i hx
      obtain ⟨nd,avoid⟩ := ih (insert x U)
      constructor
      · exact List.nodup_cons.mpr ⟨fun he => avoid x he (mem_insert_self _ _), nd⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hy|hy
        · exact hy.symm ▸ hx
        · exact fun he => avoid y hy (mem_insert_of_mem he)

theorem memoization {F : Labels h q} {cap spent : ℕ}
    (xs : List (Point h q)) (U : Finset (Point h q)) (V : Finset (Path h))
    (non : V.Nonempty)
    (stable : ∀ x ∈ U, ∀ b ∈ V, ∀ c ∈ V, decide (x ∈ F b) = decide (x ∈ F c))
    (play : Win F cap (firsts U xs) V spent) : Win F cap xs V spent := by
  induction xs generalizing U V spent with
  | nil => exact play
  | cons x xs ih =>
    rw [firsts] at play
    rw [Win]
    split at play
    · rename_i hx
      obtain ⟨b,hb⟩ := non
      refine ⟨decide (x ∈ F b), ?_⟩
      intro y hy
      obtain ⟨c,hc⟩ := hy
      obtain ⟨hc,cy⟩ := mem_filter.mp hc
      have same : keep F V x y = V :=
        filter_true_of_mem (fun a ha => (stable x hx a ha c hc).trans cy)
      rw [same, loss, if_pos ((stable x hx b hb c hc).trans cy), Nat.add_zero]
      exact ih U V ⟨b,hb⟩ stable play
    · rw [Win] at play
      obtain ⟨g,hg⟩ := play
      refine ⟨g, ?_⟩
      intro y hy
      apply ih (insert x U) _ hy _ (hg y hy)
      intro z hz b hb c hc
      obtain ⟨hb,by'⟩ := mem_filter.mp hb
      obtain ⟨hc,cy⟩ := mem_filter.mp hc
      rcases mem_insert.mp hz with he|he
      · subst z
        exact by'.trans cy.symm
      · exact stable z he b hb c hc

theorem all_announcements {k : ℕ} (large : 16 ≤ k) :
    ∃ (H : Buckets (k*k) (2^(6*k))) (F : Labels (k*k) (2^(6*k))),
      Realizes H F ∧ Function.Injective F ∧
      ∀ xs : List (Point (k*k) (2^(6*k))), Win F (26*k) xs univ 0 := by
  obtain ⟨H,F,real,inj,play⟩ := square_block large
  refine ⟨H,F,real,inj,fun xs => ?_⟩
  exact memoization xs ∅ _ ⟨fun _ => false, mem_univ _⟩ (by simp)
    (play _ (firsts_props ∅ xs).1)

end Compressed
