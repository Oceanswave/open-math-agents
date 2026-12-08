import ReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset

def rising (P:ℕ→Prop) [DecidablePred P] (l r:ℕ) : Finset ℕ :=
  (Finset.Ico l r).filter (fun j=>¬P j ∧ P (j+1))
def falling (P:ℕ→Prop) [DecidablePred P] (l r:ℕ) : Finset ℕ :=
  (Finset.Ico l r).filter (fun j=>P j ∧ ¬P (j+1))

theorem count_directions (P:ℕ→Prop) [DecidablePred P] (l r:ℕ) (lr:l≤r) :
    (rising P l r).card+(if P l then 1 else 0)=(falling P l r).card+(if P r then 1 else 0) := by
  induction r,lr using Nat.le_induction with
  | base=>simp [rising,falling]
  | succ k lk ih=>
    unfold rising falling at ih ⊢
    rw [Nat.Ico_succ_right_eq_insert_Ico lk]
    by_cases a:P k <;> by_cases b:P (k+1) <;>
      simp [Finset.filter_insert,a,b] at ih ⊢ <;> omega

def higher (n j:ℕ):Prop:=2^n*(vertex n j).1 < j*(vertex n j).2
instance (n j:ℕ):Decidable (higher n j):=by unfold higher;infer_instance

theorem seed_vertices (k:ℕ) : vertex (5+k) (13*2^k)=(5,12) ∧ vertex (5+k) (14*2^k)=(3,7) := by
  induction k with
  | zero=>decide
  | succ k ih=>
    have e (a:ℕ): a*2^(k+1)=2*(a*2^k):=by rw [pow_succ];ring
    simpa only [Nat.add_succ,e,even_vertex] using ih

theorem seed_point_values (k:ℕ):point (5+k) (13*2^k)=5/12 ∧ point (5+k) (14*2^k)=3/7 := by
  obtain ⟨a,b⟩:=seed_vertices k
  simp [point,a,b]

theorem seed_signs (k:ℕ):¬higher (5+k) (13*2^k) ∧ higher (5+k) (14*2^k) := by
  have p:0<2^k:=(by positivity : 0<(2:ℕ)^k)
  obtain ⟨a,b⟩:=seed_vertices k
  simp only [higher,a,b,pow_add]
  constructor <;> norm_num <;> omega

theorem seed_fits (k:ℕ):14*2^k≤2^(5+k) := by rw [pow_add];norm_num

theorem strict_point_order {n a b:ℕ} (lt:a<b) (fit:b≤2^n) : point n a < point n b := by
  have h:=width n a (by omega)
  have z:0<1/(((vertex n a).2:ℝ)*((vertex n (a+1)).2:ℝ)):=by
    exact one_div_pos.mpr (mul_pos (by exact_mod_cast positive n a) (by exact_mod_cast positive n (a+1)))
  exact (sub_pos.mp (h ▸ z)).trans_le (point_order (by omega) fit)

theorem falls_are_reversals (k:ℕ):falling (higher (5+k)) (13*2^k) (14*2^k)=reversedEdges (5+k) := by
  let n:=5+k
  let l:=13*2^k
  let r:=14*2^k
  have fit:r≤2^n:=seed_fits k
  obtain ⟨pe,qe⟩:=seed_point_values k
  change point n l=5/12 at pe
  change point n r=3/7 at qe
  obtain ⟨left,right⟩:=seed_signs k
  change ¬higher n l at left
  change higher n r at right
  ext j
  change j∈falling (higher n) l r ↔ j∈reversedEdges n
  simp only [falling,Finset.mem_filter,Finset.mem_Ico,mem_reversedEdges]
  constructor
  · rintro ⟨⟨lj,jr⟩,up,dn⟩
    have l':l<j:=lt_of_le_of_ne lj (fun e=>left (e ▸ up))
    have r':j+1<r:=lt_of_le_of_ne (by omega) (fun e=>dn (e ▸ right))
    have low:5/12<point n j:=pe ▸ strict_point_order l' (by omega)
    have high:point n (j+1)<3/7:=qe ▸ strict_point_order r' fit
    have below:5/12<point n (j+1):=low.trans (strict_point_order (by omega) (by omega))
    have a:=(bounds_at n (j+1)).1.mpr below
    have b:=(bounds_at n (j+1)).2.mpr high
    have ne:=nonzero_vertex (show j+1≤2^n by omega) (by omega) (by omega)
    exact ⟨by omega,(bounds_at ..).1.mpr low,b,up,lt_of_le_of_ne (le_of_not_gt dn) ne⟩
  · rintro ⟨size,lo,hi,up,dn⟩
    have v:= (bounds_at ..).1.mp lo
    have w:= (bounds_at ..).2.mp hi
    have i:l<j:=by
      by_contra! e
      exact (not_lt_of_ge (pe ▸ point_order e (by omega : l≤2^n))) v
    have h:j+1<r:=by
      by_contra! e
      exact (not_lt_of_ge (qe ▸ point_order e (by omega : j+1≤2^n))) w
    exact ⟨⟨i.le,by omega⟩,up,not_lt_of_ge dn.le⟩

def crossingEdges (k:ℕ) : Finset ℕ :=
  rising (higher (5+k)) (13*2^k) (14*2^k) ∪ reversedEdges (5+k)

theorem crossing_card (k:ℕ) : (crossingEdges k).card=2*(reversedEdges (5+k)).card+1 := by
  have h:=count_directions (higher (5+k)) (13*2^k) (14*2^k) (by omega)
  obtain ⟨lo,hi⟩:=seed_signs k
  simp only [if_neg lo,if_pos hi,Nat.add_zero,falls_are_reversals] at h
  unfold crossingEdges
  rw [Finset.card_union_of_disjoint]
  · omega
  · apply Finset.disjoint_left.mpr
    intro j rise fall
    exact (Finset.mem_filter.mp rise).2.1 (mem_reversedEdges.mp fall).2.2.2.1

#print axioms falls_are_reversals
#print axioms crossing_card
end MinkowskiSeparation.MixedGrowth.Chords

