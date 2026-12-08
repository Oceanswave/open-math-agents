import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1
/-! At the first reversed edge, follow its older endpoint back to birth. The displacements at prior fan vertices and at the opposite birth parent give the normalized inequalities. Credit: @Oceanswave. -/
namespace ReversedFareyArithmetic
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)

theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]

noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith
private theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega
theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
theorem adjacent_change {P:ℕ→Prop} {i j:ℕ} (lt:i < j) (left:P i) (right:¬P j):
    ∃ k:ℕ,i≤k ∧ k < j ∧ P k ∧ ¬P (k+1):=by
  induction j,lt using Nat.le_induction with
  | base=>exact ⟨i,by omega,by omega,left,right⟩
  | succ j bound ih=>
    by_cases now:P j
    · exact ⟨j,by omega,by omega,now,right⟩
    · obtain ⟨k,l,h,a,b⟩:=ih now
      exact ⟨k,l,by omega,a,b⟩
theorem nonzero_vertex {n i:ℕ} (fit:i≤2^n) (lo:0 < (vertex n i).1)
    (hi:2*(vertex n i).1 < (vertex n i).2):i*(vertex n i).2≠2^n*(vertex n i).1:=by
  induction n generalizing i with
  | zero=>
    norm_num at fit
    interval_cases i <;> norm_num [vertex] at *
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
      rw [even_vertex] at lo hi ⊢
      rw [pow_succ] at fit ⊢
      intro eq
      apply ih (by omega : j≤2^n) lo hi
      nlinarith only [eq]
    · cases n with
      | zero=>
        norm_num at fit
        interval_cases i <;> norm_num [vertex,add] at *
      | succ n=>
        intro eq
        have cop:Nat.Coprime (2^(n+2)) i:=(Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left _
        have dvd:2^(n+2) ∣ i*(vertex (n+2) i).2:=eq ▸ dvd_mul_right _ _
        exact (not_le_of_gt (small_denom n i fit)) (Nat.le_of_dvd (positive (n+2) i) (cop.dvd_of_dvd_mul_left dvd))

theorem bounds_at (n k:ℕ):
    (5*(vertex n k).2 < 12*(vertex n k).1 ↔ 5/12 < point n k) ∧
    (7*(vertex n k).1 < 3*(vertex n k).2 ↔ point n k < 3/7):=by
  have dp:0 < ((vertex n k).2:ℝ):=by exact_mod_cast positive n k
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) dp,div_lt_div_iff₀ dp (by norm_num : (0:ℝ) < 7)]
  norm_cast
  constructor <;> simp only [Nat.mul_comm]

theorem integer_row_adjacent:reversedRow ↔ ∃ n i:ℕ,reversedEdge n i:=by
  constructor
  · rintro ⟨n,i,j,ij,fit,lo,hi,up,dn⟩
    let P:=fun k=>2^n*(vertex n k).1 < k*(vertex n k).2
    obtain ⟨k,ik,kj,pos,neg⟩:=adjacent_change (P:=P) ij up (not_lt_of_ge dn.le)
    have a:=((bounds_at n i).1.mp lo).trans_le (point_order ik (by omega))
    have b:point n (k+1) < 3/7:=(point_order (by omega : k+1≤j) fit).trans_lt ((bounds_at n j).2.mp hi)
    have a':5/12 < point n (k+1):=a.trans_le (point_order (by omega) (by omega))
    have low:5*(vertex n (k+1)).2 < 12*(vertex n (k+1)).1:=(bounds_at ..).1.mpr a'
    have high:7*(vertex n (k+1)).1 < 3*(vertex n (k+1)).2:=(bounds_at ..).2.mpr b
    have nz:=nonzero_vertex (by omega : k+1≤2^n) (by omega) (by omega)
    exact ⟨n,k,by omega,(bounds_at ..).1.mpr a,high,pos,lt_of_le_of_ne (le_of_not_gt neg) nz⟩
  · rintro ⟨n,i,fit,rest⟩
    exact ⟨n,i,i+1,by omega,by omega,rest⟩


def den (n j:ℕ):ℕ:=(vertex n j).2
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl
def fanNeighbor (v w:Frac) (t:ℕ):Frac:=(v.1+t*w.1,v.2+t*w.2)

theorem fan_vertices (n i t:ℕ):let j:=2^t*(i+1)
    vertex (n+t) (j-1)=fanNeighbor (vertex n i) (vertex n (i+1)) t ∧
    vertex (n+t) j=vertex n (i+1) ∧
    vertex (n+t) (j+1)=fanNeighbor (vertex n (i+2)) (vertex n (i+1)) t:=by
  induction t with
  | zero=>simp [fanNeighbor]
  | succ t ih=>
    let j:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have id:2^(t+1)*(i+1)=2*j:=by dsimp [j];rw [pow_succ];ring
    change vertex (n+t) (j-1)=_ at l
    change vertex (n+t) j=_ at c
    change vertex (n+t) (j+1)=_ at r
    dsimp only
    rw [id,←Nat.add_assoc,show 2*j-1=2*(j-1)+1 by omega,odd_vertex,even_vertex,odd_vertex,
      show j-1+1=j by omega,l,c,r]
    simp [add,fanNeighbor,Nat.succ_mul] <;> omega
theorem edge_children {n i:ℕ} (rev:reversedEdge n i):
  (reversedEdge (n+1) (2*i) ∨ reversedEdge (n+1) (2*i+1)) ∧
  ¬(reversedEdge (n+1) (2*i) ∧ reversedEdge (n+1) (2*i+1)):=by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  let m:=2*i+1
  have ml:2*i ≤ m:=by dsimp [m];omega
  have mr:m≤2*(i+1):=by dsimp [m];omega
  have bound:2*(i+1)≤2^(n+1):=by rw [pow_succ];omega
  have e (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  have l:5/12 < point (n+1) m:=by
    apply lt_of_lt_of_le _ (point_order ml (mr.trans bound))
    rw [e];exact (bounds_at ..).1.mp lo
  have r:point (n+1) m < 3/7:=by
    apply lt_of_le_of_lt (point_order mr bound) _
    rw [e];exact (bounds_at ..).2.mp hi
  have l':5*(vertex (n+1) m).2 < 12*(vertex (n+1) m).1:=(bounds_at ..).1.mpr l
  have r':7*(vertex (n+1) m).1 < 3*(vertex (n+1) m).2:=(bounds_at ..).2.mpr r
  have neq:=nonzero_vertex (mr.trans bound) (by omega) (by omega)
  have pos:2^(n+1)*(vertex (n+1) (2*i)).1 < 2*i*(vertex (n+1) (2*i)).2:=by
    rw [even_vertex,pow_succ];nlinarith only [up]
  have neg:2*(i+1)*(vertex (n+1) (2*(i+1))).2 < 2^(n+1)*(vertex (n+1) (2*(i+1))).1:=by
    rw [even_vertex,pow_succ];nlinarith only [dn]
  have eq:2*i+1+1=2*(i+1):=by omega
  constructor
  · rcases lt_or_gt_of_ne neq with low|high
    · apply Or.inl
      exact ⟨by omega,by rw [even_vertex];exact lo,r',pos,low⟩
    · apply Or.inr
      refine ⟨by omega, l',?_,high,?_⟩
      · rw [eq,even_vertex];exact hi
      · rw [eq];exact neg
  · rintro ⟨left,right⟩
    exact (not_lt_of_ge left.2.2.2.2.le) right.2.2.2.1

theorem edge_at_all_depths {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    ∃ j:ℕ,2^k*i ≤ j ∧ j < 2^k*(i+1) ∧ reversedEdge (n+k) j:=by
  induction k with
  | zero=>exact ⟨i,by simp,by simp,by simpa using rev⟩
  | succ k ih=>
    obtain ⟨j,lo,hi,w⟩:=ih
    have top:2^k*(i+1)=2^k*i+2^k:=by ring
    have a:2^(k+1)*i=2*(2^k*i):=by rw [pow_succ];ring
    have b:2^(k+1)*(i+1)=2*(2^k*(i+1)):=by rw [pow_succ];ring
    rcases (edge_children w).1 with l|r
    · exact ⟨2*j,by omega,by omega,l⟩
    · exact ⟨2*j+1,by omega,by omega,r⟩
def falling (P:ℕ→Prop) [DecidablePred P] (l r:ℕ) : Finset ℕ :=
  (Finset.Ico l r).filter (fun j=>P j ∧ ¬P (j+1))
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

open Finset
instance (n i : ℕ) : Decidable (reversedEdge n i) := by unfold reversedEdge;infer_instance

def reversedEdges (n : ℕ) := (Finset.range (2^n)).filter (reversedEdge n)
@[simp] theorem mem_reversedEdges {n i : ℕ} : i ∈ reversedEdges n ↔ reversedEdge n i := by
  simp only [reversedEdges,mem_filter,mem_range]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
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
theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega
noncomputable def gap (q d M t:ℕ):ℝ:=1/((q:ℝ)*(d+t*q))-1/((M:ℝ)*2^t)
noncomputable def disp (n j:ℕ):ℝ:=(j:ℝ)/2^n-point n j

theorem values {n i:ℕ} (sz:i+1<2^n) (t:ℕ):
    let j:=i+1;let J:=2^t*j
    let q:=den n j;let b:=den n i;let d:=den n (i+2)
    disp (n+t) J=disp n j ∧
    disp (n+t) (J-1)=disp n j+gap q b (2^n) t ∧
    disp (n+t) (J+1)=disp n j-gap q d (2^n) t := by
  let j:=i+1
  let J:=2^t*j
  have pow0:0<(2:ℕ)^t:=Nat.two_pow_pos _
  have pos:0<J:=Nat.mul_pos pow0 (by dsimp [j];omega)
  have fit:J<2^(n+t):=by rw [pow_add,mul_comm (2^n)];exact Nat.mul_lt_mul_of_pos_left sz pow0
  have id:J-1+1=J:=by omega
  obtain ⟨left,mid,right⟩:=fan_vertices n i t
  change vertex (n+t) J=vertex n j at mid
  change vertex (n+t) (J-1)=fanNeighbor (vertex n i) (vertex n j) t at left
  change vertex (n+t) (J+1)=fanNeighbor (vertex n (i+2)) (vertex n j) t at right
  have point_ :point (n+t) J=point n j:=by unfold point;rw [mid]
  have ord_ :(J:ℝ)/2^(n+t)=(j:ℝ)/2^n:=by dsimp [J];push_cast;rw [pow_add];field_simp
  have D:disp (n+t) J=disp n j:=by unfold disp;rw [point_,ord_]
  have W:=width (n+t) J fit
  have V:=width (n+t) (J-1) (by omega)
  rw [id] at V
  rw [mid,right] at W
  rw [mid,left] at V
  have B:point (n+t) J-point (n+t) (J-1)=1/((den n j:ℝ)*((den n i:ℝ)+t*den n j)):=by
    simpa only [fanNeighbor,den,Nat.cast_add,Nat.cast_mul,mul_comm] using V
  have C:point (n+t) (J+1)-point (n+t) J=1/((den n j:ℝ)*((den n (i+2):ℝ)+t*den n j)):=by
    simpa only [fanNeighbor,den,Nat.cast_add,Nat.cast_mul] using W
  refine ⟨D,?_,?_⟩
  · change disp (n+t) (J-1)=disp n j+gap (den n j) (den n i) (2^n) t
    rw [←D];unfold disp gap
    rw [Nat.cast_sub pos,Nat.cast_one,sub_div,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    linarith only [B]
  · change disp (n+t) (J+1)=disp n j-gap (den n j) (den n (i+2)) (2^n) t
    rw [←D];unfold disp gap
    rw [Nat.cast_add,Nat.cast_one,add_div,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    linarith only [C]

theorem above {n j:ℕ} (_:j≤2^n):higher n j ↔ 0<disp n j:=by
  unfold higher disp point
  rw [sub_pos,div_lt_div_iff₀ (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2) (by positivity)]
  norm_cast;rw [Nat.mul_comm (vertex n j).1]
theorem seed_edge_signs {k j:ℕ}:
    reversedEdge (5+k) j ↔ (13*2^k≤j ∧ j<14*2^k) ∧ 0<disp (5+k) j ∧ disp (5+k) (j+1)<0 := by
  rw [←mem_reversedEdges,←falls_are_reversals]
  simp only [falling,Finset.mem_filter,Finset.mem_Ico]
  by_cases w:13*2^k≤j ∧ j<14*2^k
  · simp only [w,true_and]
    have fit:=seed_fits k
    have L:=point_order w.1 (by omega : j≤2^(5+k))
    have R:=point_order (by omega : j+1≤14*2^k) fit
    obtain ⟨le_,ri⟩:=seed_point_values k
    rw [le_] at L;rw [ri] at R
    let n:=5+k
    have dp:0<((vertex n (j+1)).2:ℝ):=by exact_mod_cast positive n (j+1)
    have a:0<point n (j+1):=(by norm_num : (0:ℝ)<5/12).trans (L.trans_lt (strict_point_order (by omega) (by omega)))
    have b:point n (j+1)<1/2:=R.trans_lt (by norm_num)
    unfold point at a b
    have al:0<(vertex n (j+1)).1:=by exact_mod_cast (div_pos_iff_of_pos_right dp).mp a
    have hb:=(div_lt_div_iff₀ dp (by norm_num : (0:ℝ)<2)).mp b
    have ar:2*(vertex n (j+1)).1<(vertex n (j+1)).2:=by
      exact_mod_cast (by linarith only [hb] : (2:ℝ)*(vertex n (j+1)).1<(vertex n (j+1)).2)
    have nz:disp (5+k) (j+1)≠0:=by
      intro zero
      have eq:=sub_eq_zero.mp zero
      have h:=(div_eq_div_iff (by positivity : (2:ℝ)^n≠0) dp.ne').mp eq
      apply nonzero_vertex (show j+1≤2^n by dsimp[n];omega) al ar
      exact_mod_cast (by linarith only [h] : ((j+1:ℕ):ℝ)*(vertex n (j+1)).2=2^n*(vertex n (j+1)).1)
    rw [above (by omega),above (by omega)]
    simp only [not_lt];exact and_congr_right (fun _=>⟨fun v=>v.lt_of_ne nz,fun v=>v.le⟩)
  · simp [w]
def inner (b h:ℕ):Prop:=13*2^(b+1)<2*h+1 ∧ 2*h+1<14*2^(b+1)
def level (b:ℕ):ℕ:=5+(b+1)
def anchor (h:ℕ):ℕ:=2*h+1
def neighbor (h:ℕ) (right:Bool):ℕ:=if right then 2*h+2 else 2*h
def qden (b h:ℕ):ℕ:=den (level b) (anchor h)
def dden (b h:ℕ) (right:Bool):ℕ:=den (level b) (neighbor h right)
def edgeAt (b h:ℕ) (right:Bool) (t:ℕ):Prop:=
  let J:=2^t*anchor h
  reversedEdge (level b+t) (if right then J else J-1)
noncomputable def signedDisp (b h:ℕ) (right:Bool):ℝ:=
  if right then disp (level b) (anchor h) else -disp (level b) (anchor h)

theorem inner_fit {b h:ℕ} (win:inner b h):2*h+1<2^(level b):=win.2.trans_le (seed_fits _)
theorem neighbor_bound {b h:ℕ} (win:inner b h) (side:Bool):dden b h side≤qden b h := by
  have sz:=inner_fit win
  change 2*h+1<2^((5+b)+1) at sz
  rw [pow_succ] at sz
  obtain ⟨_,l,r⟩:=birth_neighbors (show h<2^(5+b) by omega) (q:=den ((5+b)+1) (2*h+1)) rfl
  cases side <;> first | exact l | exact r

theorem edgeAt_iff {b h:ℕ} (win:inner b h) (side:Bool) (t:ℕ):
    edgeAt b h side t ↔ 0<signedDisp b h side ∧
      signedDisp b h side<gap (qden b h) (dden b h side) (2^level b) t := by
  let n:=level b
  let j:=anchor h
  let J:=2^t*j
  have tp:0<2^t:=Nat.two_pow_pos _
  have lo:13*2^(b+1+t)<J:=by
    rw [pow_add 2 (b+1) t,←Nat.mul_assoc,mul_comm _ (2^t)]
    exact Nat.mul_lt_mul_of_pos_left win.1 tp
  have hi:J<14*2^(b+1+t):=by
    rw [pow_add 2 (b+1) t,←Nat.mul_assoc,mul_comm _ (2^t)]
    exact Nat.mul_lt_mul_of_pos_left win.2 tp
  obtain ⟨v,l,r⟩:=values (i:=2*h) (inner_fit win) t
  change disp (n+t) J=disp n j at v
  change disp (n+t) (J-1)=disp n j+gap (qden b h) (dden b h false) (2^n) t at l
  change disp (n+t) (J+1)=disp n j-gap (qden b h) (dden b h true) (2^n) t at r
  have eq:n+t=5+(b+1+t):=by dsimp [n,level];omega
  cases side
  · change reversedEdge (n+t) (J-1) ↔ 0 < -disp n j ∧ -disp n j < _
    rw [eq,seed_edge_signs,←eq,show J-1+1=J by omega,l,v]
    have w:13*2^(b+1+t)≤J-1 ∧ J-1<14*2^(b+1+t):=by omega
    simp only [w,true_and]
    constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith
  · change reversedEdge (n+t) J ↔ 0<disp n j ∧ disp n j < _
    rw [eq,seed_edge_signs,←eq,v,r]
    have w:13*2^(b+1+t)≤J ∧ J<14*2^(b+1+t):=⟨lo.le,hi⟩
    simp only [w,true_and,sub_neg]
    rfl
theorem index_birth {k i:ℕ} (lo:13*2^k < i) (hi:i < 14*2^k):
    ∃ b h t:ℕ, inner b h ∧ k=b+1+t ∧ i=2^t*anchor h := by
  induction k generalizing i with
  | zero=>norm_num at lo hi;omega
  | succ k ih=>
    rcases Nat.mod_two_eq_zero_or_one i with e|o
    · obtain ⟨j,rfl⟩:∃ j,i=2*j:=⟨i/2,by omega⟩
      rw [pow_succ] at lo hi
      obtain ⟨b,h,t,w,bk,ij⟩:=ih (i:=j) (by omega) (by omega)
      exact ⟨b,h,t+1,w,by omega,by rw [ij,pow_succ];ring⟩
    · let h:=i/2
      have e:i=2*h+1:=by dsimp [h];omega
      exact ⟨k,h,0,⟨e ▸ lo,e ▸ hi⟩,rfl,by simpa only [pow_zero,one_mul,anchor] using e⟩
theorem interior_indices {k i:ℕ} (hit:reversedEdge (5+k) i):
    13*2^k < i ∧ i+1<14*2^k := by
  have mem:=mem_reversedEdges.mpr hit
  rw [←falls_are_reversals] at mem
  obtain ⟨w,left,right⟩:=Finset.mem_filter.mp mem
  obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp w
  obtain ⟨l,r⟩:=seed_signs k
  exact ⟨lo.lt_of_ne (fun eq=>l (eq ▸ left)),(show i+1≤14*2^k by omega).lt_of_ne (fun eq=>right (eq ▸ r))⟩

theorem older_anchor {k i:ℕ} (hit:reversedEdge (5+k) i):
    ∃ b h t:ℕ,∃ side:Bool,inner b h ∧ 0<t ∧ k=b+1+t ∧ edgeAt b h side t := by
  obtain ⟨lo,hi⟩:=interior_indices hit
  rcases Nat.mod_two_eq_zero_or_one i with even|odd
  · obtain ⟨b,h,t,w,eq,center⟩:=index_birth lo (by omega : i<14*2^k)
    have tp:0<t:=by
      by_contra! z
      have e:t=0:=by omega
      simp [e,anchor] at center
      omega
    refine ⟨b,h,t,true,w,tp,eq,?_⟩
    change reversedEdge (level b+t) (2^t*anchor h)
    simpa only [center,eq,level,Nat.add_assoc] using hit
  · obtain ⟨b,h,t,w,eq,center⟩:=index_birth (lo.trans (Nat.lt_succ_self _)) hi
    have tp:0<t:=by
      by_contra! z
      have e:t=0:=by omega
      simp [e,anchor] at center
      omega
    refine ⟨b,h,t,false,w,tp,eq,?_⟩
    change reversedEdge (level b+t) (2^t*anchor h-1)
    rw [←center,show i+1-1=i by omega,level,Nat.add_assoc (5:ℕ),←eq]
    exact hit
def neighborAt (h:ℕ) (side:Bool) (t:ℕ):ℕ:=
  let J:=2^t*anchor h
  if side then J+1 else J-1
noncomputable def neighborDisp (b h:ℕ) (side:Bool) (t:ℕ):ℝ:=
  let x:=disp (level b+t) (neighborAt h side t)
  if side then x else -x

theorem fan_in_seed {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    13*2^(b+1+t)≤neighborAt h s t ∧ neighborAt h s t≤14*2^(b+1+t) := by
  have lo:=Nat.mul_lt_mul_of_pos_left w.1 (Nat.two_pow_pos t)
  have hi:=Nat.mul_lt_mul_of_pos_left w.2 (Nat.two_pow_pos t)
  rw [pow_add 2 (b+1) t]
  have id (k:ℕ): k*(2^(b+1)*2^t)=2^t*(k*2^(b+1)):=by ring
  rw [id,id]
  cases s <;> simp only [neighborAt,anchor,Bool.false_eq_true,if_false,if_true] <;> omega

theorem neighbor_sign {b h:ℕ} (win:inner b h) (s:Bool) (t:ℕ):
    neighborDisp b h s t=signedDisp b h s-gap (qden b h) (dden b h s) (2^level b) t := by
  obtain ⟨_,l,r⟩:=values (i:=2*h) (inner_fit win) t
  cases s
  · change -disp (level b+t) (2^t*(2*h+1)-1)= -disp (level b) (2*h+1)-_
    rw [l];unfold qden dden anchor neighbor;simp only [Bool.false_eq_true,if_false];ring
  · exact r

theorem neighbor_denom {b h:ℕ} (_:inner b h) (s:Bool) (t:ℕ):
    den (level b+t) (neighborAt h s t)=dden b h s+t*qden b h := by
  obtain ⟨l,_,r⟩:=fan_vertices (level b) (2*h) t
  cases s
  · exact congrArg Prod.snd l
  · exact congrArg Prod.snd r

theorem den_split (b h:ℕ) (s:Bool):dden b h s+dden b h (!s)=qden b h := by
  have e:den (level b) (2*h+2)=den (5+b) (h+1):=by
    rw [show 2*h+2=2*(h+1) by omega];exact den_even ..
  have l:den (level b) (2*h)=den (5+b) h:=den_even ..
  have q:qden b h=den (5+b) h+den (5+b) (h+1):=den_mid ..
  cases s
  · change den (level b) (2*h)+den (level b) (2*h+2)=qden b h
    rw [e,l,q]
  · change den (level b) (2*h+2)+den (level b) (2*h)=qden b h
    rw [e,l,q,Nat.add_comm]

noncomputable def θ (b h:ℕ) (s:Bool):ℝ:=(dden b h s:ℝ)/(qden b h:ℝ)
noncomputable def z (b h:ℕ) (s:Bool):ℝ:=(qden b h:ℝ)^2*signedDisp b h s
noncomputable def mass (b h:ℕ):ℝ:=(qden b h:ℝ)^2/(2:ℝ)^level b

theorem complementary (b h:ℕ) (s:Bool):θ b h (!s)=1-θ b h s ∧ z b h (!s)= -z b h s := by
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have e:(dden b h s:ℝ)+dden b h (!s)=qden b h:=by exact_mod_cast den_split b h s
  constructor
  · unfold θ;field_simp [qp.ne'];linarith only [e]
  · cases s <;> simp [z,signedDisp]

theorem theta_bounds (b h:ℕ) (s:Bool):0<θ b h s ∧ θ b h s<1:=by
  have dp:0<(dden b h s:ℝ):=by exact_mod_cast positive (level b) (neighbor h s)
  have ep:0<(dden b h (!s):ℝ):=by exact_mod_cast positive (level b) (neighbor h (!s))
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have e:(dden b h s:ℝ)+dden b h (!s)=qden b h:=by exact_mod_cast den_split b h s
  unfold θ;exact ⟨div_pos dp qp,(div_lt_one qp).mpr (by linarith)⟩

theorem mass_pos (b h:ℕ):0 < mass b h:=by
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  unfold mass;positivity

theorem scaled {b h:ℕ} (win:inner b h) (s:Bool) (t:ℕ) :
    (den (level b+t) (neighborAt h s t):ℝ)^2 * neighborDisp b h s t =
      (θ b h s+t)^2*(z b h s+mass b h/2^t-1/(θ b h s+t)) := by
  rw [neighbor_denom win s t,neighbor_sign win s t]
  let q:ℝ:=qden b h;let d:ℝ:=dden b h s
  have qp:0<q:=by dsimp[q];exact_mod_cast positive (level b) (anchor h)
  have dp:0<d:=by dsimp[d];exact_mod_cast positive (level b) (neighbor h s)
  have denp:0<d+t*q:=by positivity
  unfold gap θ z mass
  push_cast
  change (d+t*q)^2*(signedDisp b h s-(1/(q*(d+t*q))-1/(2^level b*2^t)))=
    (d/q+t)^2*(q^2*signedDisp b h s+q^2/2^level b/2^t-1/(d/q+t))
  have e:d/q+t=(d+t*q)/q:=by field_simp
  rw [e]
  field_simp [qp.ne',denp.ne'];ring
def floorAt (r z H:ℝ) (j:ℕ):Prop:=1/(r-j)+1/(8*(r-j)^2)≤z+2^j*H
def ceilingAt (r z H:ℝ):Prop:=z+H/2≤1/(r+1)-1/(8*(r+1)^2)
theorem first_fan (rev:reversedRow): ∃ b h u:ℕ,∃ side:Bool,inner b h ∧
    edgeAt b h side (u+1) ∧ ∀ l≤u,¬edgeAt b h side l := by
  classical
  obtain ⟨n,i,v⟩:=integer_row_adjacent.mp rev
  obtain ⟨j,_,_,good⟩:=edge_at_all_depths v 5
  have ex:∃ k:ℕ,∃ j:ℕ,reversedEdge (5+k) j:=⟨n,j,Nat.add_comm n 5 ▸ good⟩
  obtain ⟨j,yes⟩:=Nat.find_spec ex
  obtain ⟨b,h,t,side,w,tp,eq,hit⟩:=older_anchor yes
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
  refine ⟨b,h,u,side,w,hit,?_⟩
  intro l le early
  have prev:b+1+l < Nat.find ex:=by omega
  apply Nat.find_min ex prev
  unfold edgeAt level at early
  exact ⟨_,by simpa only [Nat.add_assoc] using early⟩

def vertexFloor : Prop := ∀ k j:ℕ,13*2^k≤j → j≤14*2^k →
    (1:ℝ)/8≤(den (5+k) j:ℝ)^2*|disp (5+k) j|

theorem scaled_floor (all_:vertexFloor) {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    (1:ℝ)/8≤|(den (level b+t) (neighborAt h s t):ℝ)^2*neighborDisp b h s t| := by
  obtain ⟨lo,hi⟩:=fan_in_seed w s t
  have a:=all_ _ _ lo hi
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  cases s <;> simpa only [neighborDisp,Bool.false_eq_true,if_false,if_true,abs_neg,level,Nat.add_assoc] using a

theorem scaled_signs (all_:vertexFloor) {b h u:ℕ} {s:Bool} (w:inner b h)
    (hit:edgeAt b h s (u+1)) (first:∀ l≤u,¬edgeAt b h s l):
    1/8≤z b h s ∧
    (let r:=θ b h s+u;let H:=mass b h/2^u
     ceilingAt r (z b h s) H ∧ ∀ j≤u,floorAt r (z b h s) H j) := by
  let r:=θ b h s+u
  let H:=mass b h/2^u
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have θp:=(theta_bounds b h s).1
  obtain ⟨center,high⟩:=(edgeAt_iff w s (u+1)).mp hit
  have floorC:=all_ (b+1) (anchor h) w.1.le w.2.le
  have absC:|signedDisp b h s|=|disp (level b) (anchor h)|:=by cases s <;> simp [signedDisp]
  change 1/8≤(qden b h:ℝ)^2*|disp (level b) (anchor h)| at floorC
  rw [←absC,abs_of_pos center] at floorC
  refine ⟨floorC,?_,?_⟩
  · have neg:neighborDisp b h s (u+1)<0:=by rw [neighbor_sign w];linarith only [high]
    have nonpos:(den (level b+(u+1)) (neighborAt h s (u+1)):ℝ)^2*neighborDisp b h s (u+1)≤0:=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) neg.le
    have F:=scaled_floor all_ w s (u+1)
    rw [abs_of_nonpos nonpos,scaled w] at F
    have D:0<r+1:=by dsimp[r];positivity
    have m:mass b h/2^(u+1)=H/2:=by dsimp[H];rw [pow_succ,div_div]
    have e:θ b h s+(u+1:ℕ)=r+1:=by dsimp[r];push_cast;ring
    rw [e,m] at F
    have div:1/8/(r+1)^2≤1/(r+1)-(z b h s+H/2):=(div_le_iff₀ (sq_pos_of_pos D)).mpr (by linarith only [F])
    have id:1/8/(r+1)^2=1/(8*(r+1)^2):=div_div ..
    change ceilingAt r (z b h s) H
    unfold ceilingAt;rw [id] at div;linarith only [div]
  · intro j le
    let l:=u-j
    have room:l+j=u:=by dsimp[l];omega
    have neg:0≤neighborDisp b h s l:=by
      by_contra! small
      apply first l (by omega)
      apply (edgeAt_iff w s l).mpr
      rw [neighbor_sign w] at small
      exact ⟨center,by linarith only [small]⟩
    have F:=scaled_floor all_ w s l
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) neg),scaled w] at F
    have e:θ b h s+(l:ℝ)=r-j:=by
      have eq:(l:ℝ)+j=u:=by exact_mod_cast room
      dsimp[r];linarith only [eq]
    have D:0<r-j:=e ▸ add_pos_of_pos_of_nonneg θp (Nat.cast_nonneg l)
    have m:mass b h/2^l=2^j*H:=by
      dsimp[H];rw [←room,pow_add];field_simp
    rw [e,m] at F
    have div:1/8/(r-j)^2≤z b h s+2^j*H-1/(r-j):=(div_le_iff₀ (sq_pos_of_pos D)).mpr (by linarith only [F])
    rw [div_div] at div
    change floorAt r (z b h s) H j
    unfold floorAt;linarith only [div]
theorem scaled_from_integers {k j:ℕ}
    (floor_:(2:ℤ)^(5+k)≤8*(den (5+k) j:ℤ)*|(j:ℤ)*den (5+k) j-(2:ℤ)^(5+k)*(vertex (5+k) j).1|):
    1/8≤(den (5+k) j:ℝ)^2*|disp (5+k) j| := by
  let n:=5+k;let q:ℝ:=den n j;let a:ℝ:=(vertex n j).1;let M:ℝ:=2^n
  have qp:0<q:=by dsimp [q,den];exact_mod_cast positive n j
  have mp:0<M:=by dsimp [M];positivity
  have h:M≤8*q*|(j:ℝ)*q-M*a|:=by dsimp [M,q,a,n];exact_mod_cast floor_
  have e:(j:ℝ)*q-M*a=(M*q)*disp n j:=by
    change (j:ℝ)*q-M*a=(M*q)*((j:ℝ)/M-a/q)
    field_simp [qp.ne',mp.ne']
  rw [e,abs_mul,abs_of_pos (mul_pos mp qp)] at h
  by_contra! bad
  have gap:=mul_lt_mul_of_pos_left bad (show 0<8*M by positivity)
  change 8*M*(q^2*|disp n j|)<_ at gap
  linarith only [h,gap]

theorem normalized_opposite (all_:vertexFloor) {b h u:ℕ} {s:Bool} (w:inner b h):
    1/8≤|(1-θ b h s)+(1-θ b h s)^2*(z b h s-2^u*(mass b h/2^u))|:=by
  let e:=1-θ b h s
  have ep:0<e:=sub_pos.mpr (theta_bounds b h s).2
  obtain ⟨op,zz⟩:=complementary b h s
  have hF:=scaled_floor all_ w (!s) 0
  rw [scaled w,op,zz] at hF
  change 1/8≤|(e+(0:ℕ))^2*(-z b h s+mass b h/2^0-1/(e+(0:ℕ)))| at hF
  norm_num only [Nat.cast_zero,add_zero,pow_zero,div_one] at hF
  have id:e^2*(-z b h s+mass b h-1/e)= -(e+e^2*(z b h s-mass b h)):=by field_simp [ep.ne'];ring
  rw [id,abs_neg] at hF
  have cancel:(2:ℝ)^u*(mass b h/2^u)=mass b h:=by field_simp
  rwa [cancel]


end ReversedFareyArithmetic
open ReversedFareyArithmetic
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  have eq (n i:ℕ): V n i=ReversedFareyArithmetic.vertex n i:=by
    induction n generalizing i with
    | zero=>rfl
    | succ n ih=>
      change (if i%2=0 then V n (i/2) else ((V n (i/2)).1+(V n (i/2+1)).1,(V n (i/2)).2+(V n (i/2+1)).2))=_
      rw [ReversedFareyArithmetic.vertex.eq_2];simp only [ih,ReversedFareyArithmetic.add]
  change (∀ k j:ℕ,let n:=5+k;let q:=(V n j).2;13*2^k≤j → j≤14*2^k → (2:ℤ)^n≤8*(q:ℤ)*|(j:ℤ)*q-(2:ℤ)^n*(V n j).1|) → (∃ n i:ℕ,i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → _
  simp only [eq]
  intro floor_ rev
  have all_:vertexFloor:=fun k j low high=>scaled_from_integers (floor_ k j low high)
  obtain ⟨b,h,u,s,w,hit,old⟩:=first_fan (integer_row_adjacent.mpr rev)
  obtain ⟨anchor,new_,priors⟩:=scaled_signs all_ w hit old
  have th:=theta_bounds b h s
  exact ⟨_,_,_,u,th.1,th.2,anchor,div_pos (mass_pos b h) (by positivity),new_,priors,normalized_opposite all_ w⟩
