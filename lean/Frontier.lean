module

public import Branch
import Lean.Elab.Tactic.Omega

/-! After each announced layer all surviving branches agree internally on
the corresponding prefix. There are at most 2^u branches in any layer. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d u m t i : ℕ} {X : Type} {F : Path d → X → Bool}

def reachable (F : Path d → X → Bool) (u : ℕ) (L : List (Branch d)) : Prop :=
  ∀ xs, ∃ v ∈ L, Can F u xs v.1 v.2

theorem dispatch_all (mp : 1 < m) (L : List (Branch d))
    (all : ∀ v ∈ L, solvent u m t v) (x : X) :
    ∃ J, (∀ w ∈ J, solvent u m (t+1) w ∧ ∃ v ∈ L, Desc F [x] v w) ∧
      expense u J ≤ expense u L ∧
      (∀ xs v, v ∈ L → Can F u (x :: xs) v.1 v.2 → ∃ w ∈ J, Can F u xs w.1 w.2) := by
  induction L with
  | nil => exact ⟨[],by simp,le_refl _,by simp⟩
  | cons v L ih =>
    obtain ⟨B,next,cost,wins⟩ := dispatch (F := F) mp (all v (by simp)) x
    obtain ⟨J,safe,le,play⟩ := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    refine ⟨B++J,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hb|hj
      · exact ⟨(next _ hb).1,v,by simp,(next _ hb).2⟩
      · obtain ⟨s,z,hz,a⟩ := safe _ hj
        exact ⟨s,z,List.mem_cons_of_mem _ hz,a⟩
    · simp only [expense,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add cost le
    · intro xs z hz game
      rcases List.mem_cons.mp hz with eq|hz
      · subst z
        obtain ⟨w,hw,win⟩ := wins xs game
        exact ⟨w,List.mem_append.mpr (.inl hw),win⟩
      · obtain ⟨w,hw,win⟩ := play xs z hz game
        exact ⟨w,List.mem_append.mpr (.inr hw),win⟩

theorem advance_frontier (mp : 1 < m) (xs : List X) (L : List (Branch d))
    (all : ∀ v ∈ L, solvent u m t v) (play : reachable F u L) :
    ∃ J, (∀ w ∈ J, solvent u m (t+xs.length) w ∧ ∃ v ∈ L, Desc F xs v w) ∧
      expense u J ≤ expense u L ∧ reachable F u J := by
  induction xs generalizing t L with
  | nil =>
    refine ⟨L,?_,le_refl _,play⟩
    exact fun v hv => ⟨all _ hv,v,hv,Subset.rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨B,good,le,ext⟩ := dispatch_all (F := F) mp L all x
    have live : reachable F u B := by
      intro rest
      obtain ⟨v,hv,w⟩ := play (x::rest)
      exact ext rest v hv w
    obtain ⟨J,solv,cost,wins⟩ := ih B (fun _ hw => (good _ hw).1) live
    refine ⟨J,?_,cost.trans le,wins⟩
    intro w hw
    obtain ⟨safe,z,hz,sub,agree⟩ := solv _ hw
    obtain ⟨_,v,hv,first,hit⟩ := good _ hz
    rw [List.length_cons, show t+(xs.length+1)=t+1+xs.length by omega]
    refine ⟨safe,v,hv,fun _ h => first (sub h),?_⟩
    intro y hy b hb c hc
    rcases List.mem_cons.mp hy with eq|h
    · exact hit y (List.mem_singleton.mpr eq) b (sub hb) c (sub hc)
    · exact agree y h b hb c hc

theorem count_branches (u : ℕ) (L : List (Branch d)) : L.length ≤ expense u L := by
  induction L with
  | nil => exact le_refl _
  | cons v L ih =>
    have cp : 0 < coins u v := Nat.two_pow_pos _
    change L.length + 1 ≤ coins u v + expense u L
    omega

def consistent (i : ℕ) (v : Branch d) : Prop :=
  ∀ b ∈ v.1, ∀ c ∈ v.1, ∀ j : Fin d, j.val < i → b j = c j

def layer (F : Path d → X → Bool) (u m i : ℕ) : Prop :=
  ∃ (L : List (Branch d)) (t : ℕ), t ≤ i*2^u ∧ expense u L ≤ 2^u ∧
    (∀ v ∈ L, solvent u m t v ∧ consistent i v) ∧ reachable F u L

theorem first_layer (play : ∀ xs, Can F u xs univ 0) : layer F u m 0 := by
  let v : Branch d := (univ,0)
  refine ⟨[v],0,Nat.zero_le _,?_,?_,?_⟩
  · simp [expense,coins,v]
  · intro w hw
    rw [List.mem_singleton.mp hw]
    constructor
    · refine ⟨⟨fun _ => false,mem_univ _⟩, Nat.zero_le _,?_⟩
      simp [v,Path]
    · intro b _ c _ j hj
      omega
  · exact fun xs => ⟨v,List.mem_singleton_self _,play xs⟩

theorem next_layer (mp : 1 < m) (tree : Tracks F) (hi : i < d) (current : layer F u m i) :
    layer F u m (i+1) := by
  obtain ⟨Q,hit,causal⟩ := tree
  obtain ⟨L,t,lim,cost,all,live⟩ := current
  let j : Fin d := ⟨i,hi⟩
  let rep := fun v : Branch d =>
    if hv : v ∈ L then Classical.choose (all v hv).1.1 else (fun _ => false)
  have rep_mem : ∀ v ∈ L, rep v ∈ v.1 := by
    intro v hv
    unfold rep
    rw [dif_pos hv]
    exact Classical.choose_spec (all v hv).1.1
  let xs := L.map fun v => Q (rep v) j
  obtain ⟨J,safe,le,reach⟩ :=
    advance_frontier mp xs L (fun _ hv => (all _ hv).1) live
  refine ⟨J,t+xs.length,?_,le.trans cost,?_,reach⟩
  · have size : xs.length ≤ 2^u := by
      rw [show xs.length = L.length from List.length_map _]
      exact (count_branches _ _).trans cost
    rw [Nat.succ_mul]
    exact Nat.add_le_add lim size
  · intro w hw
    obtain ⟨solv,v,hv,sub,agree⟩ := safe _ hw
    refine ⟨solv,?_⟩
    intro b hb c hc a ha
    have same := (all _ hv).2
    by_cases lt : a.val < i
    · exact same b (sub hb) c (sub hc) a lt
    · have aj : a = j := Fin.ext (show a.val = i by omega)
      subst a
      have query : Q (rep v) j ∈ xs := List.mem_map.mpr ⟨v,hv,rfl⟩
      have primitive : ∀ z ∈ w.1, F z (Q (rep v) j) = z j := by
        intro z hz
        have eq := causal (rep v) z j (fun a ha => same _ (rep_mem _ hv) z (sub hz) a ha)
        rw [eq,hit]
      exact (primitive _ hb).symm.trans
        ((agree _ query b hb c hc).trans (primitive _ hc))

theorem final_layer (mp : 1 < m) (tree : Tracks F)
    (play : ∀ xs, Can F u xs univ 0) : layer F u m d := by
  have aux : ∀ i ≤ d, layer F u m i := by
    intro i
    induction i with
    | zero => exact fun _ => first_layer play
    | succ i ih =>
      intro hi
      exact next_layer mp tree hi (ih (by omega))
  exact aux d (le_refl d)

theorem layer_charge (mp : 1 < m) (tree : Tracks F)
    (play : ∀ xs, Can F u xs univ 0) :
    ∃ t ≤ d*2^u, 2^d*(m-1)^t ≤ m^u*m^t := by
  obtain ⟨L,t,lim,_,all,live⟩ := final_layer mp tree play
  obtain ⟨v,hv,_⟩ := live []
  obtain ⟨⟨_,budget,pay⟩,same⟩ := all _ hv
  have one : v.1.card ≤ 1 := card_le_one.mpr (fun b hb c hc =>
    funext (fun j => same b hb c hc j j.isLt))
  refine ⟨t,lim,pay.trans (Nat.mul_le_mul_right _ ?_)⟩
  simpa only [one_mul] using
    Nat.mul_le_mul one (Nat.pow_le_pow_right (by omega : 0 < m) budget)

end Compressed
