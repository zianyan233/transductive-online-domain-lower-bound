module

public import Cover
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Uniform list certificates imply a version-space cap for the stopping test.
The same observed error positions are used by the whole assigned group. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

variable {h q T R : ℕ}

noncomputable def version (F : Labels h q) (B Y : Finset (Point h q)) :
    Finset (Path h) :=
  univ.filter (fun b => B ∩ F b = Y)

noncomputable def alarmList (H : Buckets h q) (F : Labels h q)
    (T : ℕ) (A : Finset (Point h q)) : Finset (Path h) :=
  univ.filter (fun b => A ⊆ F b ∧ (A ∩ trace H b).card ≤ T)

def SmallFull (F : Labels h q) (R : ℕ) : Prop :=
  ∀ S Y : Finset (Point h q), S.card = R → (version F S Y).card < R

def SmallAlarm (H : Buckets h q) (F : Labels h q) (T R : ℕ) : Prop :=
  ∀ A : Finset (Point h q), A.card = 2*T → (alarmList H F T A).card < R

noncomputable def errors (H : Buckets h q) (B Y : Finset (Point h q)) (e : Index h) :
    Finset (Point h q) :=
  B.filter fun x => decide (x ∈ proto H e) ≠ decide (x ∈ Y)

theorem alarm_group {H : Buckets h q} {F : Labels h q}
    {S B Y : Finset (Point h q)} (bs : B ⊆ S) (cap : SmallAlarm H F T R)
    (e : Index h) (err : 2*T ≤ (errors H B Y e).card) :
    ((version F B Y).filter (fun b => Fits H F S T b e)).card ≤ R := by
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq err
  apply le_trans (b := (alarmList H F T A).card) _ (cap A size).le
  apply card_le_card
  intro b hb
  obtain ⟨hv, dom, lim⟩ := mem_filter.mp hb
  have hist : B ∩ F b = Y := (mem_filter.mp hv).2
  have witness : ∀ x ∈ A, x ∈ B ∧ x ∈ F b ∧ x ∉ proto H e := by
    intro x hx
    obtain ⟨hxB, wrong⟩ := mem_filter.mp (sub hx)
    have np : x ∉ proto H e := by
      intro hxP
      have hy : x ∈ Y := by
        rw [←hist]
        exact mem_inter.mpr ⟨hxB, dom hxP⟩
      simp [hxP, hy] at wrong
    have hy : x ∈ Y := by
      by_contra hn
      simp [np, hn] at wrong
    rw [←hist] at hy
    exact ⟨hxB, (mem_inter.mp hy).2, np⟩
  refine mem_filter.mpr ⟨mem_univ _, fun x hx => (witness x hx).2.1, ?_⟩
  apply le_trans _ lim
  apply card_le_card
  intro x hx
  obtain ⟨hxA, hp⟩ := mem_inter.mp hx
  obtain ⟨hxB, hxF, hn⟩ := witness x hxA
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨bs hxB, hp⟩, hxF⟩, hn⟩

theorem adaptive_decoding {H : Buckets h q} {F : Labels h q}
    {S B Y : Finset (Point h q)} {E : Finset (Index h)}
    (bs : B ⊆ S) (cap : SmallAlarm H F T R)
    (cover : ∀ b, ∃ e ∈ E, Fits H F S T b e)
    (alarm : ∀ e ∈ E, 2*T ≤ (errors H B Y e).card) :
    (version F B Y).card ≤ E.card * R := by
  let group := fun e => (version F B Y).filter (fun b => Fits H F S T b e)
  have sub : version F B Y ⊆ E.biUnion group := by
    intro b hb
    obtain ⟨e, he, ok⟩ := cover b
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hb, ok⟩⟩
  exact (card_le_card sub).trans
    (card_biUnion_le_card_mul E group R fun e he => alarm_group bs cap e (alarm e he))

/-- One fixed expert family works for every adaptive history on S. -/
theorem stopping_certificate {H : Buckets h q} {F : Labels h q}
    (hpos : 0 < h) (real : Realizes H F)
    (sparse : Sparse H T R) (full : SmallFull F R) (cap : SmallAlarm H F T R)
    (S : Finset (Point h q)) (size : S.card = R) :
    ∃ E : Finset (Index h), E.Nonempty ∧ E.card ≤ R*h ∧
      ∀ B Y : Finset (Point h q), B ⊆ S →
      (B.card = R ∨ ∀ e ∈ E, 2*T ≤ (errors H B Y e).card) →
      (version F B Y).card ≤ E.card * R := by
  obtain ⟨C, cn, csize, maximal⟩ := greedy (sparse S size)
  let E := C ×ˢ (univ : Finset (Fin h))
  have en : E.Nonempty := by
    obtain ⟨b, hb⟩ := cn
    exact ⟨(b, ⟨0,hpos⟩), mem_product.mpr ⟨hb, mem_univ _⟩⟩
  refine ⟨E, en, ?_, ?_⟩
  · change (C ×ˢ (univ : Finset (Fin h))).card ≤ R*h
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right h csize
  · intro B Y bs stop
    rcases stop with same|alarm
    · have pos : 1 ≤ E.card := card_pos.mpr en
      exact (full B Y same).le.trans (by simpa only [one_mul] using Nat.mul_le_mul_right R pos)
    · exact adaptive_decoding bs cap (prefix_cover hpos cn real maximal) alarm

end Compressed

