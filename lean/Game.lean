module

public import Decoder
public import Weight
import Lean.Elab.Tactic.Omega

/-! A finite minimax game. A learner first chooses a bit, then every
realizable response must leave a winning continuation. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {h q R T k : ℕ}

noncomputable def keep (F : Labels h q) (V : Finset (Path h))
    (x : Point h q) (y : Bool) :=
  V.filter fun b => decide (x ∈ F b) = y

def Win (F : Labels h q) (cap : ℕ) :
    List (Point h q) → Finset (Path h) → ℕ → Prop
  | [], _, spent => spent ≤ cap
  | x :: xs, V, spent => ∃ g : Bool, ∀ y : Bool, (keep F V x y).Nonempty →
      Win F cap xs (keep F V x y) (spent + loss g y)

theorem split_sizes (F : Labels h q) (V : Finset (Path h)) (x : Point h q) :
    (keep F V x true).card + (keep F V x false).card = V.card := by
  simpa [keep] using card_filter_add_card_filter_not (s := V) (fun b => x ∈ F b)

theorem halving {F : Labels h q} {cap spent : ℕ} (xs : List (Point h q))
    (V : Finset (Path h)) (non : V.Nonempty)
    (lim : 2^spent * V.card ≤ 2^cap) : Win F cap xs V spent := by
  induction xs generalizing V spent with
  | nil =>
    change spent ≤ cap
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ (card_pos.mpr non)).trans lim
  | cons x xs ih =>
    let g := decide ((keep F V x false).card < (keep F V x true).card)
    rw [Win]
    refine ⟨g, ?_⟩
    intro y pos
    apply ih _ pos
    apply le_trans _ lim
    rw [Nat.pow_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have eq := split_sizes F V x
    by_cases cg : g = y
    · simp only [loss, if_pos cg, pow_zero, one_mul]
      exact card_filter_le _ _
    · simp only [loss, if_neg cg, pow_one]
      cases y with
      | true =>
        have ht : ¬(keep F V x false).card < (keep F V x true).card :=
          fun he => cg (decide_eq_true he)
        omega
      | false =>
        have ht : (keep F V x false).card < (keep F V x true).card := by
          by_contra hn
          exact cg (decide_eq_false hn)
        omega

noncomputable def revise (Y : Finset (Point h q)) (x : Point h q) (y : Bool) :=
  if y = true then insert x Y else Y.erase x

noncomputable def advice (H : Buckets h q) (x : Point h q) (e : Index h) : Bool :=
  decide (x ∈ proto H e)

theorem revise_version (F : Labels h q) {B Y : Finset (Point h q)}
    {x : Point h q} (hx : x ∉ B) (hy : Y ⊆ B) (y : Bool) :
    version F (insert x B) (revise Y x y) = keep F (version F B Y) x y := by
  have ny : x ∉ Y := fun he => hx (hy he)
  ext b
  simp only [keep, version, mem_filter, mem_univ, true_and]
  constructor
  · intro z
    constructor
    · ext t
      by_cases te : t = x
      · subst t
        simp [hx, ny]
      · have zm := Finset.ext_iff.mp z t
        cases y <;> simpa [revise, te] using zm
    · have zm := Finset.ext_iff.mp z x
      cases y <;> simpa [revise] using zm
  · rintro ⟨z, label⟩
    ext t
    by_cases te : t = x
    · subst t
      cases y <;> simpa [revise] using label
    · have zm := Finset.ext_iff.mp z t
      cases y <;> simpa [revise, te] using zm

theorem revise_errors (H : Buckets h q) {B Y : Finset (Point h q)}
    {x : Point h q} (hx : x ∉ B) (y : Bool) (e : Index h) :
    (errors H (insert x B) (revise Y x y) e).card =
      (errors H B Y e).card + loss (advice H x e) y := by
  have no : x ∉ errors H B Y e := fun hm => hx (mem_filter.mp hm).1
  have old : ∀ t : Point h q, t ≠ x →
      (t ∈ errors H (insert x B) (revise Y x y) e ↔ t ∈ errors H B Y e) := by
    intro t ne
    cases y <;> simp [errors, revise, ne]
  have atx : x ∈ errors H (insert x B) (revise Y x y) e ↔ advice H x e ≠ y := by
    cases y <;> simp [errors, advice, revise]
  by_cases eq : advice H x e = y
  · have same : errors H (insert x B) (revise Y x y) e = errors H B Y e := by
      ext t
      by_cases ne : t = x
      · subst t
        simp only [atx, eq, ne_eq, not_true_eq_false, no, iff_self]
      · exact old t ne
    rw [same, loss, if_pos eq, Nat.add_zero]
  · have grow : errors H (insert x B) (revise Y x y) e = insert x (errors H B Y e) := by
      ext t
      by_cases ne : t = x
      · subst t
        simp [atx, eq]
      · simpa only [mem_insert, ne, false_or] using old t ne
    rw [grow, card_insert_of_notMem no, loss, if_neg eq]

/-- The first phase never restarts. When a prefix test fires, the game
continues by exact halving from the identified version space. -/
theorem prefix_game {F : Labels h q} {H : Buckets h q} (E : Finset (Index h))
    (S : Finset (Point h q)) (sz : S.card = R) (num : E.card ≤ 2^(3*k))
    (rs : R ≤ 2^(2*k)) (test : ∀ B Y : Finset (Point h q), B ⊆ S →
      (B.card = R ∨ ∀ e ∈ E, 2*T ≤ (errors H B Y e).card) →
      (version F B Y).card ≤ E.card * R)
    (tval : T = 2*k)
    (xs : List (Point h q)) (nod : xs.Nodup)
    (B Y : Finset (Point h q)) (hy : Y ⊆ B) (bs : B ⊆ S)
    (dis : ∀ x ∈ xs, x ∉ B)
    (future : ∀ x ∈ xs.take (R-B.card), x ∈ S)
    (non : (version F B Y).Nonempty)
    (w : Index h → ℕ) (m : ℕ)
    (pot : Potential E B.card m w)
    (correct : ∀ e ∈ E, w e * 2^(errors H B Y e).card = 2^B.card)
    (best : ∃ e ∈ E, (errors H B Y e).card ≤ 2*T) :
    Win F (26*k) xs (version F B Y) m := by
  induction xs generalizing B Y w m with
  | nil =>
    obtain ⟨e, he, hb⟩ := best
    have a : 2^B.card ≤ w e * 2^(2*T) := by
      rw [←correct e he]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)
    have mm := weighted_bound pot num ⟨e, he, a⟩
    rw [Win]
    omega
  | cons x xs ih =>
    by_cases stop : B.card = R ∨ ∀ e ∈ E, 2*T ≤ (errors H B Y e).card
    · obtain ⟨e, he, hb⟩ := best
      have a : 2^B.card ≤ w e * 2^(2*T) := by
        rw [←correct e he]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)
      have mm := weighted_bound pot num ⟨e, he, a⟩
      apply halving _ _ non
      calc
        _ ≤ 2^m * (2^(3*k)*2^(2*k)) :=
          Nat.mul_le_mul_left _ ((test B Y bs stop).trans (Nat.mul_le_mul num rs))
        _ ≤ _ := by
          rw [←Nat.pow_add, ←Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    have hb : B.card < R := lt_of_le_of_ne ((card_le_card bs).trans sz.le)
      (fun eq => stop (Or.inl eq))
    have small : ∃ e ∈ E, (errors H B Y e).card < 2*T := by
      by_contra hn
      exact stop (Or.inr (fun i hi => le_of_not_gt (fun ht => hn ⟨i,hi,ht⟩)))
    have hx : x ∉ B := dis x (List.mem_cons_self)
    have count := card_insert_of_notMem hx
    rw [show R - B.card = (R-(insert x B).card)+1 by omega, List.take_succ_cons] at future
    have hxs := future x List.mem_cons_self
    have subset : insert x B ⊆ S := insert_subset hxs bs
    let v := advice H x
    rw [Win]
    refine ⟨majority E w v, ?_⟩
    intro y alive
    rw [←revise_version F hx hy y] at alive ⊢
    refine ih (List.nodup_cons.mp nod).2 (insert x B) (revise Y x y) ?_ subset ?_
      ?_ alive (reward w v y) _ ?_ ?_ ?_
    · intro t ht
      cases y with
      | true =>
        rcases mem_insert.mp (show t ∈ insert x Y from ht) with eq|inY
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert_of_mem (hy inY)
      | false =>
        exact mem_insert_of_mem (hy (mem_erase.mp (show t ∈ Y.erase x from ht)).2)
    · intro t ht hv
      rcases mem_insert.mp hv with eq|old
      · subst t
        exact (List.nodup_cons.mp nod).1 ht
      · exact dis t (List.mem_cons_of_mem _ ht) old
    · exact fun t ht => future t (List.mem_cons_of_mem _ ht)
    · rw [count]
      exact advance_mass v y pot
    · intro e he
      rw [revise_errors H hx y e, count]
      exact reward_error _ w v y e (correct e he)
    · obtain ⟨e, he, bound⟩ := small
      refine ⟨e, he, ?_⟩
      rw [revise_errors H hx y e]
      unfold loss
      split <;> omega

theorem block_game {H : Buckets h q} {F : Labels h q}
    (hpos : 0 < h) (real : Realizes H F)
    (sparse : Sparse H T R) (full : SmallFull F R) (cap : SmallAlarm H F T R)
    (trange : T = 2*k) (rrange : R ≤ 2^(2*k)) (size : R*h ≤ 2^(3*k))
    (enough : R ≤ Fintype.card (Point h q))
    (xs : List (Point h q)) (nod : xs.Nodup) :
    Win F (26*k) xs univ 0 := by
  have short : (xs.take R).toFinset.card ≤ R :=
    (List.toFinset_card_le (xs.take R)).trans (by rw [List.length_take]; exact min_le_left _ _)
  obtain ⟨S, inside, _, sz⟩ := exists_subsuperset_card_eq
    (subset_univ (xs.take R).toFinset) short (by rw [card_univ]; exact enough)
  obtain ⟨E, non, num, test⟩ := stopping_certificate hpos real sparse full cap S sz
  have init : version F ∅ ∅ = univ := by simp [version]
  rw [←init]
  apply prefix_game E S sz (num.trans size) rrange test trange xs nod ∅ ∅
    (empty_subset _) (empty_subset _) _ _ _ (fun _ => 1) 0
  · exact initial_mass E
  · intro e _
    simp [errors]
  · obtain ⟨e, he⟩ := non
    exact ⟨e, he, by simp [errors]⟩
  · simp
  · intro x hx
    apply inside
    simpa only [List.mem_toFinset, card_empty, Nat.sub_zero] using hx
  · rw [init]
    exact ⟨fun _ => false, mem_univ _⟩

end Compressed

