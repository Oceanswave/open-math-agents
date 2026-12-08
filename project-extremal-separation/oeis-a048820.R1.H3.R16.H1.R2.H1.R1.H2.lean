import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R1
/-! Every prefix of either extremal fixed point satisfies an oriented denominator-product inequality. Its full dyadic cell must also escape the open exclusion interval about each tested rational. The remaining uniqueness test uses only integer arithmetic. Credit: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
open private OMA.R_oeis_a048820_R1.right_branch OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
-- Credit: @Oceanswave.
-- The compactness argument for the range comes from the project's proof of R1.H2.
namespace CapturedTuple
open Set OMA.S_oeis_a048820
private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩


abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ

def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))

def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))

def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z

private theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩

private theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out

private theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]

private theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)

theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩

end CapturedTuple

open CapturedTuple OMA.S_oeis_a048820

theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
private theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
private theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]

theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩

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

theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)

theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega

private theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h

private theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih

theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]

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

theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq

def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩

end MinkowskiSeparation
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
private theorem between {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0≤a) (hb : b≤1) (ab : a≤b) (left : f a≤a) (right : b≤f b) :
    ∃ t∈Icc a b, f t=t := by
  let g:=fun z=>f z-z
  have sub : Icc a b ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨ha.trans h.1,h.2.trans hb⟩
  have each : ContinuousOn g (Icc a b):=(hf.1.mono sub).sub continuousOn_id
  obtain ⟨z,hz,eq⟩:=intermediate_value_Icc ab each (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr left,sub_nonneg.mpr right⟩)
  exact ⟨z,hz,sub_eq_zero.mp eq⟩


end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2


end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega

noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2

theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp

theorem left_irrational {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) : Irrational x := by
  rintro ⟨q,rfl⟩
  have qp : (0:ℚ)<q:=by exact_mod_cast hx.1
  have z : 0≤q.num:=(Rat.num_nonneg.mpr qp.le)
  have v : (q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    have num : (q.num.toNat:ℝ)=(q.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg z)
    rw [num,Rat.cast_def]
  have small : q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (div_le_one (by exact_mod_cast q.den_pos : (0:ℝ)<q.den)).mp
    rw [←v]
    linarith [hx.2]
  have im:=question_eq hf q.num.toNat q.den q.den_pos small
  rw [←v,fx] at im
  exact no_left_dyadic hf hx fx _ _ im
private theorem endpoint_signs {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    f (5/12)<5/12 ∧ 3/7<f (3/7) := by
  have lo:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have hi:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at lo
  rw [hf.2.2.1] at hi
  norm_num at lo hi
  constructor <;> linarith


end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiLocalSlopes.Mesh
theorem ratio (n j : ℕ) (valid : j<2^n) :
    den n (j+1) ≤ (n+1)*den n j ∧ den n j ≤ (n+1)*den n (j+1) := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using valid
          subst j;decide
  | succ n ih=>
    have limit : j/2<2^n := by rw [pow_succ] at valid;omega
    obtain ⟨a,b⟩:=ih _ limit
    have stay (u v : ℕ) : u ≤ (n+1+1)*(u+v) := by
      exact (Nat.le_add_right u v).trans (Nat.le_mul_of_pos_left _ (by omega))
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have x : j=2*(j/2) := by omega
      have y : j+1=2*(j/2)+1 := by omega
      change _ ∧ _
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (odd_vertex n _),(congrArg (vertex (n+1)) x).trans (even_vertex n _)]
      simp only [add]
      constructor
      · rw [Nat.add_mul,Nat.one_mul];omega
      · exact stay _ _
    · have x : j=2*(j/2)+1 := by omega
      have y : j+1=2*(j/2+1) := by omega
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (even_vertex n _),(congrArg (vertex (n+1)) x).trans (odd_vertex n _)]
      simp only [add]
      constructor
      · simpa [Nat.add_comm (vertex n (j/2)).2] using stay (vertex n (j/2+1)).2 (vertex n (j/2)).2
      · rw [Nat.add_mul,Nat.one_mul];omega


end MinkowskiLocalSlopes.Mesh
namespace MinkowskiSeparation.Shadow
theorem closed_den {a b c d p q:ℕ} (det:b*c=a*d+1) (qp:0<q)
    (lo:a*q≤b*p) (hi:p*d≤c*q) : min b d≤q:=by
  let u:=b*p-a*q
  let v:=c*q-p*d
  have eu : a*q+u=b*p:=by dsimp [u];omega
  have ev : p*d+v=c*q:=by dsimp [v];omega
  have sum : b*v+d*u=q:=by
    nlinarith only [congrArg (·*q) det,congrArg (d*·) eu,congrArg (b*·) ev]
  by_cases vz:v=0
  · rw [vz,Nat.mul_zero,Nat.zero_add] at sum
    have up : 1≤u:=by
      by_contra! h
      have zz : u=0:=by omega
      rw [zz,Nat.mul_zero] at sum
      omega
    exact (min_le_right ..).trans (sum ▸ (by simpa using Nat.mul_le_mul_left d up))
  · have vp : 1≤v:=by omega
    have bnd:=Nat.mul_le_mul_left b vp
    simp only [Nat.mul_one] at bnd
    exact (min_le_left ..).trans (by omega)


end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl


end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh

def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)

private theorem one_gap {s:Box} {x:ℝ} {p q L:ℕ} (qp:0<q) (det:s.b*s.c=s.a*s.d+1)
    (cap:q < min s.b s.d) (boundB:s.b ≤ L) (boundD:s.d ≤ L) (h:insideFarey s x) :
    1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have qpR:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ qr.ne'
  have first:¬(s.a*q ≤ s.b*p ∧ p*s.d ≤ s.c*q):=by
    rintro ⟨l,r⟩
    exact (not_le_of_gt cap) (Shadow.closed_den det qp l r)
  have gap {v:ℕ} (bound:v ≤ L) (one:1 ≤ (v:ℝ)*q*|x-(p:ℝ)/q|) :
      1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
    apply one.trans
    gcongr
  by_cases low:s.b*p < s.a*q
  · apply gap boundB
    have delta:(s.b:ℝ)*p+1 ≤ (s.a:ℝ)*q:=by exact_mod_cast (show s.b*p+1 ≤ s.a*q from low)
    have mx:=mul_le_mul_of_nonneg_right h.1 qr.le
    have ab:=mul_le_mul_of_nonneg_left (le_abs_self (x-(p:ℝ)/q)) (show 0 ≤ (s.b:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.b) qpR]
  · apply gap boundD
    have high:s.c*q<p*s.d:=lt_of_not_ge (fun k=>first ⟨le_of_not_gt low,k⟩)
    have delta:(s.c:ℝ)*q+1 ≤ (p:ℝ)*s.d:=by exact_mod_cast (show s.c*q+1 ≤ p*s.d from high)
    have mx:=mul_le_mul_of_nonneg_right h.2 qr.le
    have ab:=mul_le_mul_of_nonneg_left (neg_le_abs (x-(p:ℝ)/q)) (show 0 ≤ (s.d:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.d) qpR]

theorem height_separates {n i p q:ℕ} {x:ℝ} (hi:i<2^n) (qp:0<q)
    (cap:q < min (mesh n i).b (mesh n i).d) (inside:insideFarey (mesh n i) x) :
    1 ≤ ((n:ℝ)+1)*q^2*|x-(p:ℝ)/q|:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using hi
    subst i;change q < min 1 1 at cap;omega
  | succ n ih=>
    let j:=i/2
    let s:=mesh n j
    let t:=mesh (n+1) i
    have ji:j<2^n:=by dsimp [j];rw [pow_succ] at hi;omega
    have child:t=s.left ∨ t=s.right:=by
      by_cases even:i%2=0
      · have e:i=2*j:=by dsimp [j];omega
        exact Or.inl ((congrArg (mesh (n+1)) e).trans (mesh_left n j))
      · have e:i=2*j+1:=by dsimp [j];omega
        exact Or.inr ((congrArg (mesh (n+1)) e).trans (mesh_right n j))
    have ix:insideFarey t x:=inside
    by_cases past:q < min s.b s.d
    · have px:insideFarey s x:=by
        rcases child with same|same <;> rw [same] at ix <;>
          simp only [insideFarey,Box.left,Box.right,Nat.cast_add] at ix ⊢ <;>
          constructor <;> nlinarith only [ix.1,ix.2]
      apply (ih ji past px).trans
      push_cast
      gcongr <;> linarith
    · obtain ⟨lr,rl⟩:=ratio n j ji
      change s.d ≤ (n+1)*s.b at lr
      change s.b ≤ (n+1)*s.d at rl
      have bound:s.b+s.d ≤ (n+2)*q:=by
        rcases Nat.le_total s.b s.d with le|le
        · rw [min_eq_left le] at past
          exact (show s.b+s.d ≤ (n+2)*s.b by nlinarith only [lr]).trans (Nat.mul_le_mul_left _ (le_of_not_gt past))
        · rw [min_eq_right le] at past
          exact (show s.b+s.d ≤ (n+2)*s.d by nlinarith only [rl]).trans (Nat.mul_le_mul_left _ (le_of_not_gt past))
      have both:t.b ≤ (n+2)*q ∧ t.d ≤ (n+2)*q:=by
        rcases child with same|same <;> rw [same] <;> simp only [Box.left,Box.right] <;> omega
      have id:t.b*t.c=t.a*t.d+1:=oriented (n+1) i hi
      have z:=one_gap (p:=p) qp id cap both.1 both.2 ix
      push_cast at z ⊢
      convert z using 1 <;> ring
end MinkowskiSeparation.Bisection

namespace MinkowskiSeparation.MixedGrowth

def pair (bits:ℕ→Bool):ℕ→ℕ×ℕ
  | 0=>(1,1)
  | n+1=>let p:=pair bits n
         if bits n then (p.1+p.2,p.2) else (p.1,p.1+p.2)

def height (bits:ℕ→Bool) (n:ℕ):=min (pair bits n).1 (pair bits n).2

theorem grow_coordinates (bits:ℕ→Bool):Monotone (fun n=>(pair bits n).1) ∧ Monotone (fun n=>(pair bits n).2):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro n <;> rw [pair] <;> split <;> simp

theorem height_mono (bits:ℕ→Bool):Monotone (height bits):=by
  obtain ⟨a,b⟩:=grow_coordinates bits
  intro x y le;exact min_le_min (a le) (b le)

theorem sum_growth (bits:ℕ→Bool) (n t:ℕ):
    (pair bits n).1+(pair bits n).2+t*height bits n≤(pair bits (n+t)).1+(pair bits (n+t)).2:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have low:=height_mono bits (show n≤n+t by omega)
    have a:=low.trans (min_le_left (pair bits (n+t)).1 (pair bits (n+t)).2)
    have b:=low.trans (min_le_right (pair bits (n+t)).1 (pair bits (n+t)).2)
    rw [←Nat.add_assoc,pair.eq_2,Nat.succ_mul]
    split <;> dsimp only <;> omega

def Mixed (bits:ℕ→Bool) (a b:ℕ):Prop:=∀ dir:Bool,∃ j:ℕ,a≤j ∧ j<b ∧ bits j=dir

theorem mixed_height {bits:ℕ→Bool} {a b:ℕ} (both:Mixed bits a b):
    max (pair bits a).1 (pair bits a).2 ≤ height bits b:=by
  obtain ⟨j,hj,jb,r⟩:=both true
  obtain ⟨k,hk,kb,l⟩:=both false
  obtain ⟨am,bm⟩:=grow_coordinates bits
  have aj:=am hj;have bj:=bm hj
  have ak:=am hk;have bk:=bm hk
  have ej:=am (show j+1≤b by omega)
  have ek:=bm (show k+1≤b by omega)
  change (pair bits (j+1)).1 ≤ (pair bits b).1 at ej
  change (pair bits (k+1)).2 ≤ (pair bits b).2 at ek
  rw [pair,if_pos r] at ej
  rw [pair,if_neg (by simp [l])] at ek
  dsimp only at *
  unfold height;omega

theorem multiply_height {bits:ℕ→Bool} {K:ℕ} (mix:∀ a:ℕ,0<a → Mixed bits a (K*a))
    (n:ℕ) (pos:0<n):n*height bits n ≤ height bits ((3*K)*n):=by
  have s:=sum_growth bits n (2*n)
  rw [show n+2*n=3*n by omega] at s
  have h:=mixed_height (mix (3*n) (by omega))
  rw [show K*(3*n)=3*K*n by ring] at h
  have l:=(le_max_left (pair bits (3*n)).1 (pair bits (3*n)).2).trans h
  have r:=(le_max_right (pair bits (3*n)).1 (pair bits (3*n)).2).trans h
  rw [Nat.mul_assoc] at s
  omega

theorem arbitrary_power {bits:ℕ→Bool} {K:ℕ} (kp:0<K) (mix:∀ a:ℕ,0<a → Mixed bits a (K*a))
    (k t:ℕ) (tp:0<t):t^k ≤ height bits ((3*K)^k*t):=by
  induction k with
  | zero=>
    simpa only [pow_zero,one_mul,show height bits 0=1 by rfl] using (height_mono bits (Nat.zero_le t))
  | succ k ih=>
    let n:=(3*K)^k*t
    have scale:0<(3*K)^k:=by positivity
    have nt:t≤n:=Nat.le_mul_of_pos_left _ scale
    have h:=multiply_height mix n (by omega)
    rw [pow_succ,pow_succ (3*K),Nat.mul_right_comm _ (3*K) t]
    change t^k*t ≤ height bits (n*(3*K))
    rw [Nat.mul_comm n (3*K)]
    rw [Nat.mul_comm (t^k) t];exact (Nat.mul_le_mul nt ih).trans h

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth

noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)

theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩

theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega

def sideIndex (i:ℕ) (side:Bool):ℕ:=if side then i+1 else i

theorem constant_word {y:ℝ} (yp:0≤y) (side:Bool) (n t:ℕ)
    (h:∀ j<t,bit y (n+j)=side):
    sideIndex (address y (n+t)) side=2^t*sideIndex (address y n) side:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have rec_:=address_succ yp (n+t)
    rw [h t (by omega)] at rec_
    have old:=ih (fun j less=>h j (by omega))
    rw [←Nat.add_assoc,rec_,pow_succ]
    cases side <;> simp only [sideIndex,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at * <;> nlinarith only [old]

private theorem near_edge {y:ℝ} (yp:0≤y) (n:ℕ) (side:Bool):
    |y-(sideIndex (address y n) side:ℝ)/2^n| ≤ 1/(2:ℝ)^n:=by
  have pp:0<(2:ℝ)^n:=by positivity
  have abs_(u:ℝ):|u*2^n|=|u| *(2:ℝ)^n:=by rw [abs_mul,abs_of_pos pp]
  rw [←mul_le_mul_iff_of_pos_right pp,←abs_,div_mul_cancel₀ _ pp.ne',
    sub_mul,div_mul_cancel₀ _ pp.ne',abs_le]
  obtain ⟨l,r⟩:=cell_address yp n
  cases side <;> simp only [sideIndex,Bool.false_eq_true,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> linarith only [l,r]

def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n

def DyadicLiouville (y:ℝ):Prop:=∀ e:ℕ,∃ n j:ℕ,0<n ∧ y≠(j:ℝ)/2^n ∧
    |y-(j:ℝ)/2^n| < 1/((2:ℝ)^n)^e

theorem dyadic_liouville {y:ℝ} (h:DyadicLiouville y):Liouville y:=by
  intro e
  obtain ⟨n,j,np,ne,ap⟩:=h e
  exact ⟨j,(2:ℤ)^n,one_lt_pow₀ (by norm_num) np.ne',by simpa using ne,by simpa using ap⟩

theorem dyadic_mix {y:ℝ} (yp:0≤y) (nd:Nondyadic y) (finite:¬DyadicLiouville y):
    ∃ K:ℕ,0<K ∧ ∀ a:ℕ,0<a → Mixed (bit y) a (K*a):=by
  unfold DyadicLiouville at finite
  push_neg at finite
  obtain ⟨p,avoid⟩:=finite
  let K:=p+2
  refine ⟨K,by dsimp [K];omega,?_⟩
  intro a ap dir
  by_contra! absent
  let t:=K*a-a
  have last:a+t=K*a:=by dsimp [t,K];rw [Nat.add_mul];omega
  have holds:∀ j<t,bit y (a+j)=(!dir):=by
    intro j hj
    have ne:=absent (a+j) (by omega) (by omega)
    cases dir <;> simpa using ne
  let i:=sideIndex (address y a) (!dir)
  have id_:=constant_word yp (!dir) a t holds
  change sideIndex (address y (a+t)) (!dir)=2^t*i at id_
  have near:=near_edge yp (a+t) (!dir)
  rw [id_,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel,←pow_add,last] at near
  have lower:=avoid a i ap (nd a i)
  have farther:a*p<K*a:=by dsimp [K];rw [Nat.add_mul,Nat.mul_comm p a];omega
  have upper:1/(2:ℝ)^(K*a)<1/((2:ℝ)^a)^p:=by
    rw [←pow_mul];exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) farther)
  exact (not_lt_of_ge lower) (near.trans_lt upper)

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

theorem pair_address {y:ℝ} (yp:0≤y) (yu:y<1) (n:ℕ):
    pair (bit y) n=((mesh n (address y n)).b,(mesh n (address y n)).d):=by
  induction n with
  | zero=>
    have zero:address y 0=0:=by
      unfold address;rw [pow_zero,one_mul];have z:=(Nat.floor_lt_one yp).mpr yu;omega
    rw [zero];rfl
  | succ n ih=>
    rw [pair,address_succ yp n]
    cases digit:bit y n
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left,Box.left,ih]
    · simp only [if_true,mesh_right,Box.right,ih]

theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩

theorem inverse_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yr:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (finite:¬DyadicLiouville (f x)):
    ∃ C:ℕ,0<C ∧ ∀ k t p q:ℕ,0<t → 0<q → q<t^k →
      1≤((C^k*t:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=by
  obtain ⟨K,kp,mix⟩:=dyadic_mix yr.1 nd finite
  refine ⟨3*K,by positivity,?_⟩
  intro k t p q tp qp bound
  let n:=(3*K)^k*t
  obtain ⟨sz,pos⟩:=located_address hf hx yr.1 nd n
  have h:q<height (bit (f x)) n:=bound.trans_le (arbitrary_power kp mix k t tp)
  unfold height at h
  rw [pair_address yr.1 yr.2] at h
  exact height_separates sz qp h pos

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh

def ExponentAtMostTwo (x:ℝ):Prop:=∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q≤r.den →
  1/(r.den:ℝ)^(2+ε)≤|x-(r:ℝ)|

private theorem polynomial_inverse (C:ℕ) (ε:ℝ) (ep:0<ε):∃ k Q:ℕ,∀ q≥Q,
    ∃ t:ℕ,0<t ∧ q<t^k ∧ (C^k*t+1:ℕ)≤(q:ℝ)^ε:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (2/ε)
  have pk:0<(k:ℝ):=(div_pos (by norm_num) ep).trans hk
  have kn:k≠0:=by exact_mod_cast pk.ne'
  have e:(k:ℝ)⁻¹*2 ≤ ε:=by
    have large:2<(k:ℝ)*ε:=(div_lt_iff₀ ep).mp hk
    rw [inv_mul_eq_div];exact (div_le_iff₀ pk).mpr (by linarith)
  let D:=2*C^k+1
  refine ⟨k,D^k,?_⟩
  intro q big
  have Dp:0<D:=by dsimp only [D];omega
  have qp:0<q:=(Nat.pow_pos Dp).trans_le big
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  let u:ℝ:=(q:ℝ)^(k:ℝ)⁻¹
  have du:(D:ℝ)≤u:=(Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) qr.le pk).mpr (by
    rw [Real.rpow_natCast];exact_mod_cast big)
  have ub:1≤u:=le_trans (by exact_mod_cast Dp : (1:ℝ)≤D) du
  let t:=⌊u⌋₊+1
  have gt:u<(t:ℝ):=by simp only [t,Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one u
  have cap:(t:ℝ)≤u+1:=by simp only [t,Nat.cast_add,Nat.cast_one];gcongr;exact Nat.floor_le (by linarith)
  refine ⟨t,by dsimp only [t];omega,?_,?_⟩
  · have po:=pow_lt_pow_left₀ gt (by linarith : 0≤u) kn
    have uq:u^k=(q:ℝ):=Real.rpow_inv_natCast_pow qr.le kn
    rw [uq] at po;exact_mod_cast po
  · have cv:((C^k:ℕ):ℝ)≥0:=Nat.cast_nonneg _
    have t2:(t:ℝ)≤2*u:=by linarith
    have scale:=mul_le_mul_of_nonneg_left t2 cv
    have Sq:=mul_le_mul_of_nonneg_right du (by linarith : 0≤u)
    have Dcast:(D:ℝ)=2*((C^k:ℕ):ℝ)+1:=by simp [D]
    rw [Dcast] at Sq
    have final_:u^2≤(q:ℝ)^ε:=by
      change ((q:ℝ)^(k:ℝ)⁻¹)^2≤_
      rw [←Real.rpow_mul_natCast qr.le];apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast qp) (by norm_cast)
    apply le_trans _ final_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith only [Sq,scale,ub]

theorem inverse_exponent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (inside:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (finite:¬DyadicLiouville (f x)):
    ExponentAtMostTwo x:=by
  obtain ⟨C,_,law⟩:=inverse_height hf hx inside nd finite
  intro ε ep
  obtain ⟨k,Q,choose⟩:=polynomial_inverse C ε ep
  refine ⟨Q,?_⟩
  intro r rq
  let q:=r.den
  have qp:0<q:=r.den_pos
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  obtain ⟨t,tp,tk,small⟩:=choose q rq
  let p:=r.num.toNat
  have near:|x-(p:ℝ)/q|≤|x-(r:ℝ)|:=by
    by_cases pos:0≤r.num
    · have eq:(p:ℝ)=(r.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg pos
      rw [eq,Rat.cast_def]
    · have zn:p=0:=Int.toNat_of_nonpos (le_of_not_ge pos)
      have neg:(r:ℝ)<0:=by rw [Rat.cast_def];exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge pos) qr
      rw [zn,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg (by linarith only [hx.1,neg] : 0≤x-(r:ℝ))]
      linarith
  have b:=law k t p q tp qp tk
  have s:((C^k*t:ℕ)+1:ℝ)≤(q:ℝ)^ε:=by simpa only [Nat.cast_add,Nat.cast_one] using small
  apply (div_le_iff₀ (Real.rpow_pos_of_pos qr _)).mpr
  rw [Real.rpow_add qr,Real.rpow_two]
  calc
    (1:ℝ) ≤ ((C^k*t:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=b
    _ ≤ (q:ℝ)^ε*q^2*|x-(r:ℝ)|:=by gcongr
    _ = |x-(r:ℝ)| *((r.den:ℝ)^2*(r.den:ℝ)^ε):=by dsimp only [q];ring

theorem fixed_dichotomy {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):
    DyadicLiouville x ∨ ({r:ℚ | |x-(r:ℝ)|<1/(r.den:ℝ)^2}.Infinite ∧ ExponentAtMostTwo x):=by
  by_cases h:DyadicLiouville x
  · exact Or.inl h
  · right
    have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf unit fx n j
    have dom:x∈Icc (0:ℝ) 1:=⟨unit.1.le,by linarith [unit.2]⟩
    exact ⟨Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (Orbit.left_irrational hf unit fx),
      inverse_exponent hf dom (by rw [fx];exact ⟨unit.1.le,by linarith [unit.2]⟩) (by rwa [fx]) (by rwa [fx])⟩

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth

private theorem descend {p q:ℕ} (w:ℕ) (n i u v:ℕ) (sz:i<2^n) (up:0<u) (vp:0<v) (sum:u+v=w)
    (nu:p=(mesh n i).a*u+(mesh n i).c*v) (de:q=(mesh n i).b*u+(mesh n i).d*v):
    ∃ h j z:ℕ,j<2^h ∧ 0<z ∧ p=((mesh h j).a+(mesh h j).c)*z ∧ q=((mesh h j).b+(mesh h j).d)*z:=by
  induction w using Nat.strong_induction_on generalizing n i u v with
  | h w ih=>
    rcases lt_trichotomy u v with uv|eq|vu
    · let t:=v-u
      have val:u+t=v:=Nat.add_sub_of_le uv.le
      apply ih (u+t) (by omega) (n+1) (2*i+1) u t (by rw [pow_succ];omega) up (by omega) rfl
      · rw [mesh_right];dsimp only [Box.right];nlinarith only [nu,congrArg ((mesh n i).c*·) val]
      · rw [mesh_right];dsimp only [Box.right];nlinarith only [de,congrArg ((mesh n i).d*·) val]
    · subst v
      exact ⟨n,i,u,sz,up,by rw [Nat.add_mul,nu],by rw [Nat.add_mul,de]⟩
    · let t:=u-v
      have val:v+t=u:=Nat.add_sub_of_le vu.le
      apply ih (t+v) (by omega) (n+1) (2*i) t v (by rw [pow_succ];omega) (by omega) vp rfl
      · rw [mesh_left];dsimp only [Box.left];nlinarith only [nu,congrArg ((mesh n i).a*·) val]
      · rw [mesh_left];dsimp only [Box.left];nlinarith only [de,congrArg ((mesh n i).b*·) val]

theorem rational_birth {p q:ℕ} (pp:0<p) (pq:p<q):
    ∃ h j z:ℕ,j<2^h ∧ 0<z ∧ p=((mesh h j).a+(mesh h j).c)*z ∧ q=((mesh h j).b+(mesh h j).d)*z:=by
  apply descend q 0 0 (q-p) p (by decide) (by omega) pp (by omega)
  · change p=0*(q-p)+1*p;omega
  · change q=1*(q-p)+1*p;omega

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

theorem fan_dens (n i t:ℕ):let J:=2^t*(i+1)
    den (n+t) (J-1)=den n i+t*den n (i+1) ∧
    den (n+t) J=den n (i+1) ∧ den (n+t) (J+1)=den n (i+2)+t*den n (i+1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    let J:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0<J:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have step:2^(t+1)*(i+1)=2*J:=by dsimp only [J];rw [pow_succ];ring
    dsimp only
    rw [step,←Nat.add_assoc,show 2*J-1=2*(J-1)+1 by omega,den_mid,den_even,den_mid,
      show J-1+1=J by omega]
    dsimp only [J] at *
    rw [l,c,r,Nat.succ_mul]
    omega

theorem flat_near_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i+2≤2^n)
    {q:ℕ} (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (t:ℕ)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(t+1))):
    (2:ℝ)^(n+t)*|f x-f (point n (i+1))|≤1:=by
  let J:=2^t*(i+1)
  let m:=n+t
  have S:0<(2:ℝ)^m:=by positivity
  have naturalS:0<(2:ℕ)^t:=Nat.two_pow_pos _
  have jp:0<J:=Nat.mul_pos naturalS (by omega)
  have right:J+1≤2^m:=by
    have z:=Nat.mul_le_mul_left (2^t) fit
    dsimp only [m,J];rw [pow_add];nlinarith only [z,naturalS]
  have left:J-1<2^m:=by omega
  have plus:J-1+1=J:=by omega
  obtain ⟨l,c,r⟩:=fan_dens n i t
  change den m (J-1)=_ at l
  change den m J=_ at c
  change den m (J+1)=_ at r
  rw [center] at l c r
  have mid:point m J=point n (i+1):=MinkowskiLocalSlopes.Mesh.Orbit.inherited n (i+1) t
  have qp:0<q:=center ▸ positive n (i+1)
  have capL:den m (J-1)*den m J≤q^2*(t+1):=by rw [l,c];nlinarith only [Nat.mul_le_mul_right q ld]
  have capR:den m J*den m (J+1)≤q^2*(t+1):=by rw [c,r];nlinarith only [Nat.mul_le_mul_left q rd]
  have wl:=width m (J-1) left
  have wr:=width m J (by omega)
  rw [plus] at wl
  have scale {a b:ℕ} (ap:0<a) (bp:0<b) (cap:a*b≤q^2*(t+1)):1/((q:ℝ)^2*(t+1))≤1/((a:ℝ)*b):=by
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos ap bp) (by exact_mod_cast cap)
  have gl:=scale (positive m (J-1)) (positive m J) capL
  have gr:=scale (positive m J) (positive m (J+1)) capR
  change point m J-point m (J-1)=1/((den m (J-1):ℝ)*den m J) at wl
  change point m (J+1)-point m J=1/((den m J:ℝ)*den m (J+1)) at wr
  rw [←mid,abs_lt] at close
  have a:=mesh_value hf (n:=m) (i:=J-1) left.le
  have b:=mesh_value hf right
  have cval:=mesh_value hf (n:=m) (i:=J) (by omega)
  unfold den at wl wr
  have low:point m (J-1)≤x:=by linarith only [close.1,gl,wl]
  have high:x≤point m (J+1):=by linarith only [close.2,gr,wr]
  have lowf:=Orbit.increasing hf a.1 unit low
  have highf:=Orbit.increasing hf unit b.1 high
  rw [a.2] at lowf;rw [b.2] at highf
  have lowNum:((J-1:ℕ):ℝ)=(J:ℝ)-1:=by rw [Nat.cast_sub jp,Nat.cast_one]
  rw [lowNum,div_le_iff₀ S] at lowf
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ S] at highf
  rw [←mid,cval.2]
  change (2:ℝ)^m*|f x-(J:ℝ)/2^m|≤1
  have eq:(2:ℝ)^m*|f x-(J:ℝ)/2^m|=|(2:ℝ)^m*f x-J|:=by
    calc
      _ = |(2:ℝ)^m*(f x-(J:ℝ)/2^m)|:=by rw [abs_mul,abs_of_pos S]
      _ = _:=by congr 1;field_simp
  rw [eq,abs_le]
  constructor <;> linarith only [lowf,highf]

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem vertex_num (n i:ℕ):point n i=((vertex n i).1:ℝ)/(den n i):=rfl

theorem displaced_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (sz:i≤2^n)
    (ne:f (point n i)≠point n i):
    1 ≤ ((2:ℝ)^n*den n i)*|f (point n i)-point n i|:=by
  let a:=(vertex n i).1
  let b:=den n i
  have bp:0<b:=positive n i
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have M:0<(2:ℝ)^n:=by positivity
  have val:=(mesh_value hf sz).2
  have form:point n i=(a:ℝ)/b:=rfl
  rw [val,form] at ne ⊢
  have delta:(i:ℤ)*b-(2:ℤ)^n*a≠0:=by
    intro zero;apply ne;apply (div_eq_div_iff M.ne' B.ne').mpr
    rw [mul_comm (a:ℝ)];exact_mod_cast sub_eq_zero.mp zero
  have one:1≤|(i:ℤ)*b-(2:ℤ)^n*a|:=Int.add_one_le_iff.mpr (abs_pos.mpr delta)
  change 1≤((2:ℝ)^n*b)*|(i:ℝ)/2^n-(a:ℝ)/b|
  have eq:((2:ℝ)^n*b)*|(i:ℝ)/2^n-(a:ℝ)/b|=|(i:ℝ)*b-2^n*a|:=by
    calc
      _ = |((2:ℝ)^n*b)*((i:ℝ)/2^n-(a:ℝ)/b)|:=by rw [abs_mul,abs_of_pos (mul_pos M B)]
      _ = _:=by congr 1;field_simp <;> ring
  rw [eq];exact_mod_cast one

theorem attracts_close {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q)
    (ld:den n i≤q) (rd:den n (i+2)≤q) (nonfix:f (point n (i+1))≠point n (i+1))
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(q+1))):
    |f (point n (i+1))-x| < |f (point n (i+1))-point n (i+1)|:=by
  have flat:=flat_near_vertex hf fit center ld rd unit q close
  have gap:=displaced_vertex hf (n:=n) (i:=i+1) (by omega) nonfix
  rw [center] at gap
  rw [fx,pow_add,abs_sub_comm x] at flat
  have p:0<(2:ℝ)^n:=by positivity
  have grow:(q:ℝ)<(2:ℝ)^q:=by exact_mod_cast Nat.lt_two_pow_self
  have d:0 < |f (point n (i+1))-point n (i+1)|:=abs_pos.mpr (sub_ne_zero.mpr nonfix)
  by_contra! bad
  have same:=(mul_le_mul_of_nonneg_left bad (show 0≤(2:ℝ)^n*2^q by positivity)).trans flat
  nlinarith only [same,gap,mul_pos p (mul_pos (sub_pos.mpr grow) d)]

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

theorem reduced_birth {p q:ℕ} (pp:0<p) (pq:p<q) (cop:p.Coprime q):
    ∃ n j:ℕ,j<2^n ∧ point (n+1) (2*j+1)=(p:ℝ)/q ∧ den (n+1) (2*j+1)=q:=by
  obtain ⟨n,j,z,sz,zp,nu,de⟩:=rational_birth pp pq
  have dv:z∣Nat.gcd p q:=Nat.dvd_gcd (nu ▸ dvd_mul_left ..) (de ▸ dvd_mul_left ..)
  rw [cop.gcd_eq_one] at dv
  have zz:z=1:=Nat.dvd_one.mp dv
  rw [zz,mul_one] at nu de
  refine ⟨n,j,sz,?_,?_⟩
  · rw [point,odd_vertex,nu,de];rfl
  · rw [den_mid,de];rfl

theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega

/-- A close point on the left of a rational center lies beyond the preceding mediant. -/
theorem left_window {n i q:ℕ} {x:ℝ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(q+1))):
    point n (i+1)-1/(q:ℝ)≤point n i ∧ point n i<point (n+1) (2*i+1) ∧
      point (n+1) (2*i+1)<x:=by
  have qn:0<q:=center ▸ positive n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast qn
  let b:=den n i
  have bp:0<b:=positive n i
  have br:0<(b:ℝ):=by exact_mod_cast bp
  have w:=width n i (by omega)
  have wR:=width (n+1) (2*i+1) (by rw [pow_succ];omega)
  have wL:=width (n+1) (2*i) (by rw [pow_succ];omega)
  change point n (i+1)-point n i=1/((b:ℝ)*den n (i+1)) at w
  change point (n+1) (2*i+1+1)-point (n+1) (2*i+1)=1/((den (n+1) (2*i+1):ℝ)*den (n+1) (2*i+1+1)) at wR
  have even (k:ℕ):point (n+1) (2*k)=point n k:=by unfold point;rw [even_vertex]
  rw [show 2*i+1+1=2*(i+1) by omega,even,den_even,den_mid,center] at wR
  rw [even] at wL
  have leftPositive:0<point (n+1) (2*i+1)-point n i:=by
    rw [wL];exact one_div_pos.mpr (mul_pos (by exact_mod_cast positive (n+1) (2*i)) (by exact_mod_cast positive (n+1) (2*i+1)))
  have b1:(1:ℝ)≤b:=by exact_mod_cast bp
  have cap:1/((b:ℝ)*q)≤1/q:=one_div_le_one_div_of_le qr (by nlinarith only [mul_le_mul_of_nonneg_right b1 qr.le])
  rw [center] at w
  have d:den n i+q≤q*(q+1):=by nlinarith only [ld,Nat.mul_le_mul_left q (show 1≤q from qn)]
  have broad:1/((q:ℝ)^2*(q+1)) ≤ 1/(((den n i+q:ℕ):ℝ)*q):=by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by nlinarith only [Nat.mul_le_mul_right q d] : (den n i+q)*q≤q^2*(q+1))
  refine ⟨by linarith only [cap,w],sub_pos.mp leftPositive,?_⟩
  linarith only [(abs_lt.mp close).1,wR,broad]

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

private theorem scale_cap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q)
    (past:point (n+1) (2*i+1)≤x) (before:x≤point n (i+1)) (sign:f (point n i)≤point n i):
    (2:ℝ)^n≤2*(q:ℝ)^2:=by
  have qn:0<q:=center ▸ positive n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast qn
  let b:=den n i
  have bn:0<b:=positive n i
  have br:0<(b:ℝ):=by exact_mod_cast bn
  have M:0<(2:ℝ)^n:=by positivity
  have l:=mesh_value hf (n:=n) (i:=i) (by omega)
  have r:=mesh_value hf (n:=n) (i:=i+1) (by omega)
  have ub:=Orbit.increasing hf unit r.1 before
  rw [fx,r.2,Nat.cast_add,Nat.cast_one] at ub
  rw [l.2] at sign
  have w:=width (n+1) (2*i) (by rw [pow_succ];omega)
  change point (n+1) (2*i+1)-point (n+1) (2*i)=1/((den (n+1) (2*i):ℝ)*den (n+1) (2*i+1)) at w
  have even:point (n+1) (2*i)=point n i:=by unfold point;rw [even_vertex]
  rw [even,den_even,den_mid,center,Nat.cast_add] at w
  change point (n+1) (2*i+1)-point n i=1/((b:ℝ)*(b+q)) at w
  have bound:1/((b:ℝ)*(b+q))≤1/(2:ℝ)^n:=by
    rw [add_div] at ub
    linarith only [w,past,ub,sign]
  have size: (2:ℝ)^n≤(b:ℝ)*(b+q):=by have z:=(div_le_div_iff₀ (mul_pos br (add_pos br qr)) M).mp bound;simpa using z
  have le:(b:ℝ)≤q:=by exact_mod_cast ld
  exact size.trans (by nlinarith only [mul_le_mul_of_nonneg_right le (add_nonneg br.le qr.le),mul_le_mul_of_nonneg_left le qr.le])

theorem cubic_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (fx:f x=x) {n i q:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    (nonfix:f (point n (i+1))≠point n (i+1))
    (left_:point n i<x → f (point n i)≤point n i)
    (weak:point n (i+1)<x → f (point n (i+1))≤point n (i+1)):
    1/(4*(q:ℝ)^3)≤|x-point n (i+1)|:=by
  by_contra! small
  let r:=point n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast (center ▸ positive n (i+1) : 0<q)
  have q1:1≤(q:ℝ):=by exact_mod_cast (center ▸ positive n (i+1) : 0<q)
  have threshold:1/(4*(q:ℝ)^3)≤1/((q:ℝ)^2*(q+1)):=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg (q:ℝ)),pow_pos qr 3]
  have ck:=small.trans_le threshold
  obtain ⟨_,l,past⟩:=left_window fit center ld ck
  have attract:=attracts_close hf unit fx fit center ld rd nonfix ck
  change |f r-x| < |f r-r| at attract
  by_cases lo:r<x
  · have fr:f r≤r:=weak lo
    rw [abs_of_nonpos (sub_nonpos.mpr (fr.trans lo.le)),abs_of_nonpos (sub_nonpos.mpr fr)] at attract
    linarith only [lo,attract]
  · have before:x≤r:=le_of_not_gt lo
    have cap:=scale_cap hf unit fx fit center ld past.le before (left_ (l.trans past))
    have ge:=Orbit.increasing hf unit (mesh_value hf (n:=n) (i:=i+1) (by omega)).1 before
    change f x≤f r at ge
    rw [fx] at ge
    have fr:f r<r:=by
      by_contra! large
      rw [abs_of_nonneg (sub_nonneg.mpr ge),abs_of_nonneg (sub_nonneg.mpr large)] at attract
      linarith only [attract,before]
    have gap:=displaced_vertex hf (n:=n) (i:=i+1) (by omega) nonfix
    rw [center] at gap
    change 1≤((2:ℝ)^n*q)*|f r-r| at gap
    rw [abs_of_nonpos (sub_nonpos.mpr fr.le)] at gap
    change |x-r|<_ at small
    rw [abs_of_nonpos (sub_nonpos.mpr before),lt_div_iff₀ (by positivity)] at small
    have enough: (2:ℝ)^n*q ≤ 4*(q:ℝ)^3:=by nlinarith only [mul_le_mul_of_nonneg_right cap qr.le,pow_pos qr 3]
    have w:=mul_le_mul_of_nonneg_right enough (sub_nonneg.mpr fr.le)
    have z:=mul_le_mul_of_nonneg_left (show r-f r≤r-x by linarith only [ge]) (show 0≤4*(q:ℝ)^3 by positivity)
    linarith only [small,gap,w,z]

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem repelling_cubic_interval {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a lo hi:ℝ} (nonneg:0≤lo) (upper:hi≤1)
    (half:x∈Ioo lo hi) (no:∀ (z:ℚ),lo<(z:ℝ) → (z:ℝ)<hi → f z≠z) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):
    ∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  let δ:=min (x-lo) (min (hi-x) (x-a))
  have dp:0<δ:=lt_min (sub_pos.mpr half.1) (lt_min (sub_pos.mpr half.2) (sub_pos.mpr ax))
  obtain ⟨Q,large⟩:=exists_nat_gt (4/δ)
  refine ⟨Q+1,?_⟩
  intro p q late cop
  have qp:0<q:=by omega
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have q1:1≤(q:ℝ):=by exact_mod_cast qp
  have div_lt:4/δ<(q:ℝ):=large.trans_le (by exact_mod_cast (by omega : Q≤q))
  have neighborhood:4/(q:ℝ)<δ:=(div_lt_iff₀ qr).mpr (by linarith only [(div_lt_iff₀ dp).mp div_lt])
  have dn:δ≤x-lo:=min_le_left .. 
  have dh:δ≤hi-x:=(min_le_right ..).trans (min_le_left ..)
  have da:δ≤x-a:=(min_le_right ..).trans (min_le_right ..)
  by_contra! small
  have sep:1/(4*(q:ℝ)^3)≤1/q:=by
    apply one_div_le_one_div_of_le qr
    nlinarith only [q1,mul_le_mul_of_nonneg_right q1 qr.le,mul_le_mul_of_nonneg_right q1 (sq_nonneg (q:ℝ))]
  have near:=abs_lt.mp (small.trans_le sep)
  have four:4/(q:ℝ)=4*(1/q):=by ring
  rw [four] at neighborhood
  let r:ℝ:=(p:ℝ)/q
  change -(1/(q:ℝ))<x-r ∧ x-r<1/(q:ℝ) at near
  have inv:0<1/(q:ℝ):=by positivity
  have rpos:lo<r:=by linarith only [near.2,neighborhood,dn,inv]
  have rup:r<hi:=by linarith only [near.1,neighborhood,dh,inv]
  have ar:a<r-1/(q:ℝ):=by linarith only [near.2,neighborhood,da,inv]
  have pp:0<p:=by
    apply Nat.pos_of_ne_zero
    intro eq
    have z:r=0:=by simp [r,eq]
    linarith only [rpos,z,nonneg]
  have pq:p<q:=by
    have v:(p:ℝ)/q<1:=rup.trans_le upper
    exact_mod_cast (div_lt_one qr).mp v
  obtain ⟨n,j,sz,birth,center⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz center
  let idx:=2*j
  let N:=n+1
  have rat:point N (idx+1)=r:=birth
  have fixedNe:f (point N (idx+1))≠point N (idx+1):=by
    let z:ℚ:=(p:ℚ)/q
    have cast:(z:ℝ)=r:=by simp [z,r]
    rw [rat,←cast]
    exact no z (by rwa [cast]) (by rwa [cast])
  have close:|x-point N (idx+1)|<1/((q:ℝ)^2*(q+1)):=by
    rw [rat]
    apply small.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg (q:ℝ)),pow_pos qr 3]
  have window:=left_window fit center ld close
  have start:a < point N idx:=lt_of_lt_of_le (by simpa only [rat] using ar : a<point N (idx+1)-1/(q:ℝ)) window.1
  have nearCenter:a<point N (idx+1):=by rw [rat];linarith only [ar,inv]
  have bound:=cubic_vertex hf ⟨nonneg.trans half.1.le,half.2.le.trans upper⟩ fx fit center ld rd fixedNe (repl _ start) (repl _ nearCenter)
  rw [rat] at bound
  exact (not_lt_of_ge bound) small

theorem repelling_cubic {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):
    ∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  apply repelling_cubic_interval hf le_rfl (by norm_num : (1/2:ℝ)≤1) half _ fx ax repl
  intro z lo hi fixed
  exact (Orbit.left_irrational hf ⟨lo,hi⟩ fixed) ⟨z,rfl⟩

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Filter Set
open scoped Topology

theorem nonliouville_of_cubic {x:ℝ} (xp:0<x)
    (bound:∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|):¬Liouville x:=by
  intro liou
  obtain ⟨Q,gap⟩:=bound
  obtain ⟨δ,dp,avoid⟩:=Metric.mem_nhds_iff.mp (liou.irrational.eventually_forall_le_dist_cast_rat_of_den_le Q)
  have ball:(δ/2)∈Metric.ball (0:ℝ) δ:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<δ/2)];linarith
  have finiteGap:∀ r:ℚ,r.den≤Q → δ/2≤|x-(r:ℝ)|:=avoid ball
  let η:=min (δ/2) x
  have ep:0<η:=lt_min (by linarith) xp
  obtain ⟨N,rem⟩:=exists_nat_gt (1/η)
  obtain ⟨b,size,a,_,close⟩:=((eventually_gt_atTop (N+4)).and_frequently (liou.frequently_exists_num 4)).exists
  have bp:0<b:=by omega
  have br:0<(b:ℝ):=by exact_mod_cast bp
  have four:(4:ℝ)<b:=by exact_mod_cast (show 4<b by omega)
  have inv:1/(b:ℝ)<η:=by
    apply (div_lt_iff₀ br).mpr
    have z:= (div_lt_iff₀ ep).mp rem
    have m:(N:ℝ)≤b:=by exact_mod_cast (show N≤b by omega)
    nlinarith only [z,mul_le_mul_of_nonneg_right m ep.le]
  have b4:b≤b^4:=Nat.le_self_pow (by decide) _
  have tiny:1/(b:ℝ)^4<η:=(one_div_le_one_div_of_le br (by exact_mod_cast b4)).trans_lt inv
  let r:=Rat.divInt a b
  have val:(r:ℝ)=(a:ℝ)/b:=by dsimp only [r];rw [Rat.cast_divInt];norm_cast
  rw [←val] at close
  have good:=close.trans tiny
  have big:Q≤r.den:=by
    by_contra! small
    exact (not_lt_of_ge (finiteGap r small.le)) (good.trans_le (min_le_left ..))
  have pos:0<(r:ℝ):=by
    have d:= (abs_lt.mp (good.trans_le (min_le_right ..))).2
    linarith
  have rp:r.num≥0:=Rat.num_nonneg.mpr (by exact_mod_cast pos.le)
  have rv:(r:ℝ)=(r.num.natAbs:ℝ)/r.den:=by
    rw [Rat.cast_def]
    have castAbs (v:ℤ) (pos:0≤v):(v.natAbs:ℝ)=(v:ℝ):=by cases v <;> simp_all
    rw [castAbs r.num rp]
  have bound_:=gap r.num.natAbs r.den big r.reduced
  rw [←rv] at bound_
  have den:r.den≤b:=by
    have z:((Rat.divInt a b).den:ℤ)≤(b:ℤ):=Int.le_of_dvd (by exact_mod_cast bp) (Rat.den_dvd ..)
    exact_mod_cast z
  have cap:(4:ℝ)*(r.den:ℝ)^3≤(b:ℝ)^4:=by
    have pow:(r.den:ℝ)^3≤(b:ℝ)^3:=by exact_mod_cast Nat.pow_le_pow_left den 3
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left pow (by norm_num : (0:ℝ)≤4),mul_le_mul_of_nonneg_right four.le (pow_nonneg br.le 3)]
  exact (not_lt_of_ge bound_) (close.trans_le (one_div_le_one_div_of_le (by positivity) cap))

theorem exponent_left {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):ExponentAtMostTwo x:=by
  rcases fixed_dichotomy hf half fx with li|⟨_,two⟩
  · exact (nonliouville_of_cubic half.1 (repelling_cubic hf half fx ax repl) (dyadic_liouville li)).elim
  · exact two

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

private theorem reflected_liouville {x:ℝ} (h:Liouville x):Liouville (1-x):=by
  apply forall_liouvilleWith_iff.mp
  intro p
  simpa using (h.liouvilleWith p).nat_sub 1

theorem exponent_right {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x b:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (xb:x<b) (repl:∀ v:ℝ,x<v → v<b → v≤f v):ExponentAtMostTwo x:=by
  rcases fixed_dichotomy hf half fx with bad|⟨_,good⟩
  · let y:=1-x
    let a:=max (1-b) (1/2:ℝ)
    have hy:y∈Ioo (1/2:ℝ) 1:=⟨by dsimp [y];linarith [half.2],by dsimp [y];linarith [half.1]⟩
    have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
    have fy:f y=y:=by dsimp [y];rw [hf.2.2.2.1 x xdom,fx]
    have ay:a<y:=max_lt (by dsimp only [y];linarith) hy.1
    have mirror:∀ v:ℝ,a<v → v<y → f v≤v:=by
      intro v av vy
      have lo:1-b<v:=(le_max_left ..).trans_lt av
      have high:v<1:=vy.trans hy.2
      have mid:(1/2:ℝ)<v:=(le_max_right ..).trans_lt av
      have uv:1-v∈Icc (0:ℝ) 1:=⟨by linarith,by linarith⟩
      have sv:=hf.2.2.2.1 (1-v) uv
      rw [show 1-(1-v)=v by ring] at sv
      have cf:=repl (1-v) (by dsimp only [y] at vy;linarith) (by linarith)
      linarith
    have no:∀ z:ℚ,(1/2:ℝ)<z → (z:ℝ)<1 → f z≠z:=by
      intro z above below h
      have dom:(z:ℝ)∈Icc (0:ℝ) 1:=⟨by linarith,below.le⟩
      have ff:f (1-(z:ℝ))=1-z:=by rw [hf.2.2.2.1 z dom,h]
      have hd:1-(z:ℝ)∈Ioo (0:ℝ) (1/2):=⟨by linarith,by linarith⟩
      have irr:=Orbit.left_irrational hf hd ff
      exact irr ⟨1-z,by push_cast <;> rfl⟩
    have bounds:=repelling_cubic_interval hf (by norm_num : (0:ℝ)≤1/2) le_rfl hy no fy ay mirror
    exact (nonliouville_of_cubic (by dsimp only [y];linarith [half.2] : 0<y) bounds
      (reflected_liouville (dyadic_liouville bad))).elim
  · exact good

theorem liouville_forces_inward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (no:¬ExponentAtMostTwo x):
    (∀ a<x,∃ v:ℝ,a<v ∧ v<x ∧ v<f v) ∧ (∀ b>x,∃ v:ℝ,x<v ∧ v<b ∧ f v<v):=by
  constructor
  · intro a ax;by_contra! h
    exact no (exponent_left hf half fx ax h)
  · intro b xb;by_contra! h
    exact no (exponent_right hf half fx xb h)

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem extremal_exponents {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      ExponentAtMostTwo l ∧ ExponentAtMostTwo u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  let a:ℝ:=5/12
  let b:ℝ:=3/7
  have a0:0≤a:=by norm_num [a]
  have ab:a≤b:=by norm_num [a,b]
  have b1:b≤1:=by norm_num [b]
  have sl:f a<a:= (MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).1
  have sr:b<f b:= (MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).2
  let K:={x:ℝ | x∈Icc a b ∧ f x=x}
  have dom:Icc a b ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cl:IsClosed K:=(isClosed_Icc : IsClosed (Icc a b)).isClosed_eq (hf.1.mono dom) continuousOn_id
  have co:IsCompact K:=isCompact_Icc.of_isClosed_subset cl (fun _ h=>h.1 : K ⊆ Icc a b)
  obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf a0 b1 ab sl.le sr.le
  have ne:K.Nonempty:=⟨z,hz,fz⟩
  obtain ⟨l,hl,least⟩:=co.exists_isLeast ne
  obtain ⟨u,hu,greatest⟩:=co.exists_isGreatest ne
  have inner (t:ℝ) (h:t∈K):t∈Ioo a b:=by
    obtain ⟨⟨at_,tb⟩,ft⟩:=h
    exact ⟨lt_of_le_of_ne at_ (by rintro rfl;linarith),lt_of_le_of_ne tb (by rintro rfl;linarith)⟩
  have half (t:ℝ) (h:t∈K):t∈Ioo (0:ℝ) (1/2):=by
    have l:=h.1.1
    have r:=h.1.2
    dsimp [a,b] at l r
    constructor <;> linarith
  refine ⟨l,u,inner l hl,inner u hu,hl.2,hu.2,?_,?_,fun x mem eq=>⟨least ⟨mem,eq⟩,greatest ⟨mem,eq⟩⟩⟩
  · apply exponent_left hf (half l hl) hl.2 (inner l hl).1
    intro v av vl
    by_contra! pos
    obtain ⟨w,hw,fw⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf a0 (vl.le.trans (dom hl.1).2) av.le sl.le pos.le
    have before:=least (show w∈K from ⟨⟨hw.1,hw.2.trans (vl.le.trans hl.1.2)⟩,fw⟩)
    exact (not_le.mpr vl) (before.trans hw.2)
  · apply exponent_right hf (half u hu) hu.2 (inner u hu).2
    intro v uv vb
    by_contra! neg
    obtain ⟨w,hw,fw⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf ((dom hu.1).1.trans uv.le) b1 vb.le neg.le sr.le
    have after:=greatest (show w∈K from ⟨⟨hu.1.1.trans (uv.le.trans hw.1),hw.2⟩,fw⟩)
    exact (not_le.mpr uv) (hw.1.trans after)

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem fib_mesh (n j : ℕ) :
    (vertex n j).2≤Nat.fib (n+2) ∧ (vertex n (j+1)).2≤Nat.fib (n+2) ∧
    (vertex n j).2+(vertex n (j+1)).2≤Nat.fib (n+3) := by
  induction n generalizing j with
  | zero=>simp only [vertex];split <;> split <;> decide
  | succ n ih=>
    obtain ⟨a,b,ab⟩:=ih (j/2)
    have fibStep : Nat.fib (n+4)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two (n:=n+2)
    have up : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ (n:=n+2)
    change _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+4)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega


end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set
theorem strict_flat_near_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i+2≤2^n)
    {q:ℕ} (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (t:ℕ)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(t+1))):
    (2:ℝ)^(n+t)*|f x-f (point n (i+1))|<1:=by
  let J:=2^t*(i+1)
  let m:=n+t
  have S:0<(2:ℝ)^m:=by positivity
  have naturalS:0<(2:ℕ)^t:=Nat.two_pow_pos _
  have jp:0<J:=Nat.mul_pos naturalS (by omega)
  have right:J+1≤2^m:=by
    have z:=Nat.mul_le_mul_left (2^t) fit
    dsimp only [m,J];rw [pow_add];nlinarith only [z,naturalS]
  have left:J-1<2^m:=by omega
  have plus:J-1+1=J:=by omega
  obtain ⟨l,c,r⟩:=fan_dens n i t
  change den m (J-1)=_ at l
  change den m J=_ at c
  change den m (J+1)=_ at r
  rw [center] at l c r
  have mid:point m J=point n (i+1):=MinkowskiLocalSlopes.Mesh.Orbit.inherited n (i+1) t
  have qp:0<q:=center ▸ positive n (i+1)
  have capL:den m (J-1)*den m J≤q^2*(t+1):=by rw [l,c];nlinarith only [Nat.mul_le_mul_right q ld]
  have capR:den m J*den m (J+1)≤q^2*(t+1):=by rw [c,r];nlinarith only [Nat.mul_le_mul_left q rd]
  have wl:=width m (J-1) left
  have wr:=width m J (by omega)
  rw [plus] at wl
  have scale {a b:ℕ} (ap:0<a) (bp:0<b) (cap:a*b≤q^2*(t+1)):1/((q:ℝ)^2*(t+1))≤1/((a:ℝ)*b):=by
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos ap bp) (by exact_mod_cast cap)
  have gl:=scale (positive m (J-1)) (positive m J) capL
  have gr:=scale (positive m J) (positive m (J+1)) capR
  change point m J-point m (J-1)=1/((den m (J-1):ℝ)*den m J) at wl
  change point m (J+1)-point m J=1/((den m J:ℝ)*den m (J+1)) at wr
  rw [←mid,abs_lt] at close
  have a:=mesh_value hf (n:=m) (i:=J-1) left.le
  have b:=mesh_value hf right
  have cval:=mesh_value hf (n:=m) (i:=J) (by omega)
  unfold den at wl wr
  have low:point m (J-1)<x:=by linarith only [close.1,gl,wl]
  have high:x<point m (J+1):=by linarith only [close.2,gr,wr]
  have lowf:=lt_of_le_of_ne (Orbit.increasing hf a.1 unit low.le) (by
    intro equal
    exact low.ne ((Orbit.dyadic_fiber hf unit m (J-1) (equal.symm.trans a.2)).symm))
  have highf:=lt_of_le_of_ne (Orbit.increasing hf unit b.1 high.le) (by
    intro equal
    exact high.ne (Orbit.dyadic_fiber hf unit m (J+1) (equal.trans b.2)))
  rw [a.2] at lowf;rw [b.2] at highf
  have lowNum:((J-1:ℕ):ℝ)=(J:ℝ)-1:=by rw [Nat.cast_sub jp,Nat.cast_one]
  rw [lowNum,div_lt_iff₀ S] at lowf
  rw [Nat.cast_add,Nat.cast_one,lt_div_iff₀ S] at highf
  rw [←mid,cval.2]
  change (2:ℝ)^m*|f x-(J:ℝ)/2^m|<1
  have eq:(2:ℝ)^m*|f x-(J:ℝ)/2^m|=|(2:ℝ)^m*f x-J|:=by
    calc
      _ = |(2:ℝ)^m*(f x-(J:ℝ)/2^m)|:=by rw [abs_mul,abs_of_pos S]
      _ = _:=by congr 1;field_simp
  rw [eq,abs_lt]
  constructor <;> linarith only [lowf,highf]


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
private theorem exists_fib_depth (q:ℕ):∃d:ℕ,q≤Nat.fib (d+2):=
  ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩

def firstFibDepth (q:ℕ):ℕ:=Nat.find (exists_fib_depth q)
def massBits (q:ℕ):ℕ:=2*(Nat.log 2 q+1)-firstFibDepth q
def ageFromBits (L:ℕ):ℕ:=L+2*(Nat.log 2 (L+4)+1)+4
def fibonacciAge (q:ℕ):ℕ:=ageFromBits (massBits q)

theorem first_depth_le (n i:ℕ):firstFibDepth (den n i)≤n:=
  Nat.find_min' (exists_fib_depth _) (Orbit.fib_mesh n i).1

theorem age_allowance (L:ℕ):2^L*(ageFromBits L+1)*(ageFromBits L+2) ≤ 2^ageFromBits L:=by
  let H:=Nat.log 2 (L+4)+1
  have D:L+4<2^H:=Nat.lt_pow_succ_log_self (by decide : 1<2) (L+4)
  have h:H≤L+5:=Nat.succ_le_succ (Nat.log_le_self 2 (L+4))
  have t:ageFromBits L+2≤4*2^H:=by change L+2*H+4+2≤_;omega
  have u:ageFromBits L+1≤4*2^H:=by omega
  calc
    _ ≤ 2^L*(4*2^H)*(4*2^H):=Nat.mul_le_mul (Nat.mul_le_mul_left _ u) t
    _ = 2^ageFromBits L:=by change _=2^(L+2*H+4);rw [two_mul H,pow_add,pow_add,pow_add];ring

theorem fibonacci_allowance {q n:ℕ} (bound:firstFibDepth q≤n):
    q^2*(fibonacciAge q+1)*(fibonacciAge q+2)≤2^(n+fibonacciAge q):=by
  let L:=Nat.log 2 q+1
  let e:=massBits q
  let t:=fibonacciAge q
  have Q:q≤2^L:=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  have E:2*L≤n+e:=by dsimp[L,e,massBits];omega
  have size:q^2≤2^(n+e):=calc
    _ ≤ (2^L)^2:=Nat.pow_le_pow_left Q _
    _ = 2^(2*L):=by rw [←pow_mul,Nat.mul_comm L]
    _ ≤ _:=Nat.pow_le_pow_right (by decide) E
  have allow:2^e*(t+1)*(t+2)≤2^t:=age_allowance _
  rw [pow_add]
  calc
    _ ≤ 2^(n+e)*(t+1)*(t+2):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)
    _ = 2^n*(2^e*(t+1)*(t+2)):=by rw [pow_add];ring
    _ ≤ _:=Nat.mul_le_mul_left _ allow

private theorem tube_room {t q u e:ℝ} (tall:2≤t) (qp:0<q) (allow:q^2*(t+1)*(t+2)*u≤1)
    (close:(t+4)*q^2*e<1):e+2*u < 1/(q^2*(t+1)):=by
  have a:e < 1/((t+4)*q^2):=(lt_div_iff₀ (by positivity)).mpr (by linarith only [close])
  have b:u ≤ 1/(q^2*(t+1)*(t+2)):=(le_div_iff₀ (by positivity)).mpr (by linarith only [allow])
  have c:1/((t+4)*q^2)+2*(1/(q^2*(t+1)*(t+2)))≤1/(q^2*(t+1)):=by
    field_simp
    nlinarith only [tall,mul_nonneg (sq_nonneg q) (sub_nonneg.mpr tall)]
  exact (add_lt_add_of_lt_of_le a (mul_le_mul_of_nonneg_left b (by norm_num))).trans_le c

theorem fixed_between_other_roots {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fx:f x=x) {p q:ℕ} (pos:0<p) (proper:p<q) (cop:p.Coprime q)
    (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:((fibonacciAge q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|<1):
    ∃ l u:ℝ,5/12≤l ∧ l<x ∧ x<u ∧ u≤3/7 ∧ f l=l ∧ f u=u:=by
  obtain ⟨n,j,fit,birth,denom⟩:=reduced_birth pos proper cop
  let N:=n+1
  let t:=fibonacciAge q
  let r:ℝ:=(p:ℝ)/q
  let U:ℝ:=1/2^(N+t)
  have up:0<U:=by dsimp[U];positivity
  have qp:0<(q:ℝ):=by exact_mod_cast pos.trans proper
  have t0:6≤t:=by dsimp only [t,fibonacciAge,ageFromBits];omega
  have depth:firstFibDepth q≤N:=denom ▸ first_depth_le _ _
  have budget:(q:ℝ)^2*((t:ℝ)+1)*(t+2)*U≤1:=by
    rw [show (q:ℝ)^2*((t:ℝ)+1)*(t+2)*U=q^2*(t+1)*(t+2)/2^(N+t) by dsimp[U];ring]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast fibonacci_allowance depth)
  have room:|x-r|+2*U<1/((q:ℝ)^2*(t+1)):=tube_room (by exact_mod_cast (show 2≤t by omega)) qp budget close
  have lo:5*q<12*p:=by
    have h:5*(q:ℝ)<12*p:=by have z:=(lt_div_iff₀ qp).mp win.1;linarith only [z]
    exact_mod_cast h
  have hi:7*p<3*q:=by
    have h:7*(p:ℝ)<3*q:=by have z:=(div_lt_iff₀ qp).mp win.2;linarith only [z]
    exact_mod_cast h
  have lo':5*(q:ℝ)+1≤12*p:=by exact_mod_cast (show 5*q+1≤12*p by omega)
  have hi':7*(p:ℝ)+1≤3*q:=by exact_mod_cast (show 7*p+1≤3*q by omega)
  have scale:12*(q:ℝ)≤q^2*(t+1):=by
    have a:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
    have b:(6:ℝ)≤t:=by exact_mod_cast t0
    have c:12≤(q:ℝ)*(t+1):=by nlinarith only [mul_le_mul a (by linarith : (6:ℝ)≤t+1) (by norm_num) (by positivity : 0≤(q:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right c qp.le]
  have inv:1/((q:ℝ)^2*(t+1))≤1/(12*q):=one_div_le_one_div_of_le (by positivity) scale
  have gl:1/(12*(q:ℝ))≤r-5/12:=by
    dsimp only [r];field_simp;linarith only [lo']
  have gr:1/(12*(q:ℝ))≤3/7-r:=by
    dsimp only [r];field_simp;linarith only [hi']
  have ab:=abs_le.mp (le_refl |x-r|)
  have sl:5/12<x-2*U:=by linarith only [room,inv,gl,ab.1]
  have sr:x+2*U<3/7:=by linarith only [room,inv,gr,ab.2]
  have center:point N (2*j+1)=r:=birth
  obtain ⟨sz,ld,rd⟩:=birth_neighbors fit denom
  have move (v:ℝ) (away:|v-x|≤2*U):|f v-f r|<U:=by
    have range:=abs_le.mp away
    have unit:v∈Icc (0:ℝ) 1:=⟨by linarith only [sl,range.1],by linarith only [sr,range.2]⟩
    have dist:|v-r|≤2*U+|x-r|:=(abs_sub_le v x r).trans (add_le_add away le_rfl)
    have small:|v-point N (2*j+1)|<1/((q:ℝ)^2*(t+1)):=by rw [center];linarith only [dist,room]
    have h:=strict_flat_near_vertex hf (n:=N) (i:=2*j) sz denom ld rd unit t small
    rw [center] at h
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have mid:=move x (by simpa using (by linarith only [up] : (0:ℝ)≤2*U))
  rw [fx] at mid
  have outer (v:ℝ) (hv:|v-x|=2*U):|f v-x|<2*U:=by
    have a:=move v hv.le
    have z:=abs_sub_le (f v) (f r) x
    rw [abs_sub_comm (f r) x] at z
    linarith only [z,mid,a]
  have la:=abs_lt.mp (outer (x-2*U) (by rw [show x-2*U-x= -(2*U) by ring,abs_neg,abs_of_nonneg (by positivity)]))
  have ra:=abs_lt.mp (outer (x+2*U) (by rw [show x+2*U-x=2*U by ring,abs_of_nonneg (by positivity)]))
  obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  obtain ⟨l,hl,fl⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num : (0:ℝ)≤5/12)
    (by linarith only [sr,up] : x-2*U≤1) sl.le left.le (by linarith only [la.1])
  obtain ⟨u,hu,fu⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith only [sl,up] : 0≤x+2*U)
    (by norm_num : (3/7:ℝ)≤1) sr.le (by linarith only [ra.2]) right.le
  exact ⟨l,u,hl.1,by linarith only [hl.2,up],by linarith only [hu.1,up],hu.2,fl,fu⟩

def Separated (x:ℝ):Prop:=∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
  1≤((fibonacciAge q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|

theorem extrema_fibonacci_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      Separated l ∧ Separated u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  obtain ⟨l,u,hl,hu,fl,fu,_,_,bound⟩:=extremal_exponents hf
  refine ⟨l,u,hl,hu,fl,fu,?_,?_,bound⟩
  · intro p q pp pq cop win
    by_contra! small
    obtain ⟨a,b,ha,al,_,_,fa,_⟩:=fixed_between_other_roots hf fl pp pq cop win small
    exact (not_lt_of_ge (bound a ⟨ha,al.le.trans hl.2.le⟩ fa).1) al
  · intro p q pp pq cop win
    by_contra! small
    obtain ⟨a,b,_,_,ub,hb,_,fb⟩:=fixed_between_other_roots hf fu pp pq cop win small
    exact (not_lt_of_ge (bound b ⟨hu.1.le.trans ub.le,hb⟩ fb).2) ub


end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection MinkowskiSeparation.Bisection.Fourfold Filter Set
private theorem budget {q:ℕ} (q2:2≤q) (h:ℕ):(h+5)*q+5≤8*q^(h+1):=by
  induction h with
  | zero=>simp;omega
  | succ h ih=>
    rw [pow_succ]
    have dbl:=Nat.mul_le_mul_left (8*q^(h+1)) q2
    have iq:q≤(h+5)*q:=Nat.le_mul_of_pos_left _ (by omega)
    have grow:=Nat.mul_le_mul_right 2 ih
    rw [Nat.add_mul] at *
    nlinarith only [ih,dbl,grow,iq]

theorem image_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} {p q:ℕ}
    (pp:0<p) (pq:p<q) (cop:p.Coprime q) (rep:x=(p:ℝ)/q) (h:ℕ):
    ∃ i N:ℕ,0 < i ∧ i < 2^N ∧ i.Coprime (2^N) ∧ N≤q ∧ f x=(i:ℝ)/2^N ∧
      (f x≠x → 1≤((2:ℝ)^N*q)*|f x-x|) ∧
      ∀ y∈Icc (0:ℝ) 1,|y-x|<1/(8*(q:ℝ)^(h+3)) →
        |f y-f x|<1/(8*((2:ℝ)^N)^(h+1+3)) ∧ (2:ℝ)^(N+((h+5)*q+4))*|f y-f x|≤1:=by
  have qp:0 < q:=pp.trans pq
  have q2:2≤q:=by omega
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  obtain ⟨n,j,sz,at_,denom⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz denom
  let N:=n+1
  let i:=2*j+1
  let t:=(h+5)*q+4
  have birth:point N i=x:=at_.trans rep.symm
  have np:N≤q:=by
    have orig:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n j sz
    rw [den_mid] at denom
    change (vertex n j).2+(vertex n (j+1)).2=q at denom
    dsimp only [N];omega
  have ip:0 < i:=by dsimp [i];omega
  have im:i < 2^N:=by dsimp [i,N];rw [pow_succ];omega
  have atHeight:=mesh_value hf im.le
  have encoded:f x=(i:ℝ)/2^N:=birth ▸ atHeight.2
  have odd:i.Coprime (2^N):=(Nat.coprime_two_right.mpr (by exact Nat.odd_iff.mpr (by dsimp [i];omega))).pow_right N
  refine ⟨i,N,ip,im,odd,np,encoded,?_,?_⟩
  · intro same
    have ne:f (point N i)≠point N i:=by rwa [birth]
    have gap:=displaced_vertex hf im.le ne
    change den N i=q at denom
    rwa [denom,birth] at gap
  intro y unit dx
  have allowed:q^2*(t+1)≤8*q^(h+3):=by
    have z:=Nat.mul_le_mul_left (q^2) (budget q2 h)
    rw [show h+3=h+1+2 by omega,pow_add]
    dsimp only [t]
    nlinarith only [z]
  have close:|y-point N i|<1/((q:ℝ)^2*(t+1)):=by
    rw [birth]
    exact dx.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast allowed))
  have flat:=flat_near_vertex hf fit denom ld rd unit t close
  change (2:ℝ)^(N+t)*|f y-f (point N i)|≤1 at flat
  rw [birth] at flat
  have scale:3+N*(h+4) < N+t:=by
    have v:=Nat.mul_le_mul_left (h+3) np
    dsimp only [t];nlinarith only [v]
  have upper:8*((2:ℝ)^N)^(h+1+3) < 2^(N+t):=by
    rw [←pow_mul,show h+1+3=h+4 by omega,show (8:ℝ)=2^3 by norm_num,←pow_add]
    exact pow_lt_pow_right₀ (by norm_num) scale
  refine ⟨?_,flat⟩
  have numeric:|f y-f x|≤1/(2:ℝ)^(N+t):=(le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  apply numeric.trans_lt
  exact one_div_lt_one_div_of_lt (by positivity) upper

theorem excludes_liouville {x:ℝ} (xp:0<x) (two:ExponentAtMostTwo x):¬Liouville x:=by
  obtain ⟨Q,sep⟩:=two 1 (by norm_num)
  apply nonliouville_of_cubic xp
  refine ⟨Q+1,?_⟩
  intro p q large cop
  have qp:0<q:=by omega
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  let r:ℚ:=⟨(p:ℤ),q,qp.ne',by simpa using cop⟩
  have rd:r.den=q:=rfl
  have val:(r:ℝ)=(p:ℝ)/q:=by rw [Rat.cast_def];change ((p:ℤ):ℝ)/q=(p:ℝ)/q;rw [Int.cast_natCast]
  have g:=sep r (show Q≤r.den by rw [rd];omega)
  rw [rd,val,show (2:ℝ)+1=(3:ℕ) by norm_num,Real.rpow_natCast] at g
  exact (one_div_le_one_div_of_le (pow_pos qr 3) (by nlinarith [pow_pos qr 3] : (q:ℝ)^3≤4*q^3)).trans g

theorem liouville_of_one_approximation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) (irr:Irrational x) {p q:ℕ} (pp:0 < p) (pq:p < q) (cop:p.Coprime q)
    (err:|x-(p:ℝ)/q|<1/(8*(q:ℝ)^3)):Liouville x:=by
  have all (h:ℕ):∃ P Q:ℕ,0 < P ∧ P < Q ∧ P.Coprime Q ∧ |x-(P:ℝ)/Q|<1/(8*(Q:ℝ)^(h+3)):=by
    induction h with
    | zero=>exact ⟨p,q,pp,pq,cop,err⟩
    | succ h ih=>
      obtain ⟨P,Q,hp,hq,c,eb⟩:=ih
      obtain ⟨i,N,ip,im,odd,_,val,_,chart⟩:=image_chart hf hp hq c rfl h
      have improved:=(chart x unit eb).1
      rw [fx,val] at improved
      exact ⟨i,2^N,ip,im,odd,by simpa using improved⟩
  intro n
  obtain ⟨P,Q,hp,hq,_,close⟩:=all n
  have Qp:0 < (Q:ℝ):=by exact_mod_cast hp.trans hq
  have one:1≤(Q:ℝ):=by exact_mod_cast hp.trans hq
  have pow:(Q:ℝ)^n≤(Q:ℝ)^(n+3):=pow_le_pow_right₀ one (by omega)
  refine ⟨P,Q,by exact_mod_cast (show 1 < Q by omega),?_,?_⟩
  · push_cast;intro eq;exact irr ⟨(P:ℚ)/Q,by push_cast;exact eq.symm⟩
  · push_cast;apply close.trans_le (one_div_le_one_div_of_le (pow_pos Qp n) ?_)
    nlinarith only [pow,pow_nonneg Qp.le (n+3)]

theorem uniform_cubic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (w:x∈Ioo (5/12:ℝ) (3/7)) (p q:ℕ) (qp:0 < q):
    1/(8*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  have one:1≤(q:ℝ):=by exact_mod_cast qp
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have cap:1/(8*(q:ℝ)^3)≤1/8:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [one_le_pow₀ one (n:=3)])
  by_cases pp:0 < p
  · by_cases pq:p < q
    · let g:=Nat.gcd p q
      have gp:0 < g:=Nat.gcd_pos_of_pos_right p qp
      let P:=p/g
      let Q:=q/g
      have hp:P*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
      have hq:Q*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
      have Pp:0 < P:=Nat.pos_of_ne_zero (by intro zero;rw [zero,Nat.zero_mul] at hp;omega)
      have less:P < Q:=by
        by_contra! bad
        have no:=Nat.mul_le_mul_right g bad
        omega
      have co:P.Coprime Q:=Nat.coprime_div_gcd_div_gcd gp
      have equal:(P:ℝ)/Q=(p:ℝ)/q:=by
        apply (div_eq_div_iff (by exact_mod_cast (Pp.trans less).ne' : (Q:ℝ)≠0) qr.ne').mpr
        exact_mod_cast (show P*q=p*Q by rw [←hp,←hq];ring)
      have bounded:Q≤q:=Nat.div_le_self .. 
      by_contra! small
      apply finite
      apply liouville_of_one_approximation hf ⟨half.1.le,by linarith [half.2]⟩ fx (Orbit.left_irrational hf half fx) Pp less co
      rw [equal]
      have z:0 < (Q:ℝ):=by exact_mod_cast Pp.trans less
      apply small.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left bounded 3)
    · have ge:1≤(p:ℝ)/q:=(one_le_div qr).mpr (by exact_mod_cast le_of_not_gt pq)
      exact cap.trans (by linarith only [w.2,ge,neg_le_abs (x-(p:ℝ)/q)])
  · have zero:p=0:=by omega
    rw [zero,Nat.cast_zero,zero_div,sub_zero,abs_of_pos half.1]
    exact cap.trans (by linarith only [w.1])

theorem address_div {x:ℝ} (xp:0≤x) {m n:ℕ} (le:m≤n):address x n/2^(n-m)=address x m:=by
  let t:=n-m
  have fac:(2:ℝ)^n=2^t*2^m:=by rw [←pow_add];congr 1;dsimp [t];omega
  have L:=cell_address xp m
  have R:=cell_address xp n
  rw [fac,mul_assoc] at R
  have pos:0<(2:ℝ)^t:=by positivity
  have low:(2^t*address x m:ℕ)≤address x n:=by
    have z:(2:ℝ)^t*(address x m:ℝ)<(address x n:ℝ)+1:= (mul_le_mul_of_nonneg_left L.1 pos.le).trans_lt R.2
    exact Nat.le_of_lt_succ (by exact_mod_cast z)
  have high:address x n<2^t*(address x m+1):=by
    have z:=R.1.trans_lt (mul_lt_mul_of_pos_left L.2 pos)
    exact_mod_cast z
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using low) (by simpa [Nat.mul_comm] using high)

/-- The projected cell lies at least one cell away from both coarser endpoints. -/
def interiorWord (n i a:ℕ):Prop:=
  let m:=3*a+4
  let v:=i/2^(n-m)
  let u:=i/2^(n-a)
  2^(2*a+4)*u<v ∧ v+1<2^(2*a+4)*(u+1)

instance (n i a:ℕ):Decidable (interiorWord n i a):=by unfold interiorWord;infer_instance

theorem fixed_address_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (w:x∈Ioo (5/12:ℝ) (3/7)) (n a:ℕ) (le:3*a+4≤n):
    interiorWord n (address x n) a:=by
  let m:=3*a+4
  let u:=address x a
  let v:=address x m
  let S:ℝ:=(2:ℝ)^a
  let T:ℕ:=2^(2*a+4)
  have Sp:0<S:=by dsimp [S];positivity
  have Tp:0<(T:ℝ):=by dsimp [T];positivity
  have one:(1:ℝ)≤S:=one_le_pow₀ (by norm_num)
  have deg:(2:ℝ)^m=(T:ℝ)*S:=by dsimp [m,T,S];push_cast;rw [←pow_add];congr 1;omega
  have factor:(T:ℝ)=16*S^2:=by dsimp [T,S];push_cast;rw [pow_add,Nat.mul_comm 2 a,pow_mul];ring
  have lo:0≤x-(u:ℝ)/S:=sub_nonneg.mpr ((div_le_iff₀ Sp).mpr (by simpa [mul_comm] using (cell_address half.1.le a).1))
  have hi:x-((u+1:ℕ):ℝ)/S≤0:=sub_nonpos.mpr ((le_div_iff₀ Sp).mpr (by
    push_cast;simpa [mul_comm] using (cell_address half.1.le a).2.le))
  have gapL:=uniform_cubic_gap hf half fx finite w u (2^a) (Nat.two_pow_pos _)
  have gapR:=uniform_cubic_gap hf half fx finite w (u+1) (2^a) (Nat.two_pow_pos _)
  rw [Nat.cast_pow,Nat.cast_ofNat] at gapL gapR
  change 1/(8*S^3)≤|x-(u:ℝ)/S| at gapL
  change 1/(8*S^3)≤|x-((u+1:ℕ):ℝ)/S| at gapR
  rw [abs_of_nonneg lo,div_le_iff₀ (by positivity)] at gapL
  rw [abs_of_nonpos hi,div_le_iff₀ (by positivity)] at gapR
  have lv:=cell_address half.1.le m
  change (v:ℝ)≤(2:ℝ)^m*x ∧ (2:ℝ)^m*x<(v:ℝ)+1 at lv
  rw [deg,factor] at lv
  have e:(u:ℝ)/S*S=u:=div_mul_cancel₀ _ Sp.ne'
  have e':((u+1:ℕ):ℝ)/S*S=((u+1:ℕ):ℝ):=div_mul_cancel₀ _ Sp.ne'
  have low:(T:ℝ)*u<(v:ℝ):=by
    rw [factor]
    nlinarith only [gapL,lv.2,congrArg (fun z:ℝ=>z*S^2) e]
  have high:(v:ℝ)+1<(T:ℝ)*((u+1:ℕ):ℝ):=by
    rw [factor]
    nlinarith only [gapR,lv.1,congrArg (fun z:ℝ=>z*S^2) e']
  unfold interiorWord
  dsimp only
  rw [address_div half.1.le le,address_div half.1.le (show a≤n by omega)]
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

def normalCell (n i:ℕ):Prop:=
  i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
  (vertex n i).1*2^n≤(i+1)*(vertex n i).2 ∧
  i*(vertex n (i+1)).2≤(vertex n (i+1)).1*2^n ∧
  ∀ a:Fin (n+1),3*a.val+4≤n → interiorWord n i a.val

instance (n i:ℕ):Decidable (normalCell n i):=by unfold normalCell;infer_instance

theorem normal_cell_of_exponent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (two:ExponentAtMostTwo x) (n:ℕ):
    normalCell n (address x n):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have fin:=excludes_liouville half.1 two
  have nd:Nondyadic (f x):=by rw [fx];exact fun m i=>Orbit.no_left_dyadic hf half fx m i
  obtain ⟨sz,box⟩:=located_address hf ⟨half.1.le,by linarith [half.2]⟩ (by rw [fx];exact half.1.le) nd n
  rw [fx] at sz box
  let i:=address x n
  let l:=vertex n i
  let r:=vertex n (i+1)
  change (l.1:ℝ)≤x*l.2 ∧ x*r.2≤(r.1:ℝ) at box
  have addr:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x<(i:ℝ)+1 at addr
  have P:0≤(2:ℝ)^n:=by positivity
  have xlo:5≤12*x:=by linarith [win.1]
  have xhi:7*x≤3:=by linarith [win.2]
  refine ⟨sz,?_,?_,?_,?_,fun a h=>fixed_address_interior hf half fx fin win n a.val h⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_left xlo P,addr.2] : (5:ℝ)*2^n≤12*((i:ℝ)+1))
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_left xhi P,addr.1] : (7:ℝ)*i≤3*2^n)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right box.1 P,mul_le_mul_of_nonneg_right addr.2.le (Nat.cast_nonneg l.2)] : (l.1:ℝ)*2^n≤((i:ℝ)+1)*l.2)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right box.2 P,mul_le_mul_of_nonneg_right addr.1 (Nat.cast_nonneg r.2)] : (i:ℝ)*r.2≤(r.1:ℝ)*2^n)

private def vertexCode:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
private theorem vertexCode_eq (n i:ℕ):vertexCode n i=vertex n i:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    change (if i%2=0 then vertexCode n (i/2) else ((vertexCode n (i/2)).1+(vertexCode n (i/2+1)).1,(vertexCode n (i/2)).2+(vertexCode n (i/2+1)).2)) = _
    rw [vertex]
    split <;> simp only [ih,add]

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820
private noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
private theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩


end MinkowskiSeparation.Witnesses
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
def rayArea (bits:ℕ→Bool) (n:ℕ):ℕ:=(pair bits n).1*(pair bits n).2
def meshArea (n j:ℕ):ℕ:=den n j*den n (j+1)

private theorem outer_strip {M a b c d j:ℕ} (det:b*c=a*d+1)
    (left:j*b≤M*a) (right:M*c≤(j+2)*d):M≤2*b*d:=by
  have p:=Nat.mul_le_mul_right d left
  have r:=Nat.mul_le_mul_left b right
  have id:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [p,r,id]

theorem outer_strip_area {n j:ℕ} (valid:j<2^n)
    (left:j*den n j≤2^n*(vertex n j).1)
    (right:2^n*(vertex n (j+1)).1≤(j+2)*den n (j+1)):2^n≤2*meshArea n j:=by
  unfold meshArea
  rw [←Nat.mul_assoc]
  exact outer_strip (oriented n j valid) left right

theorem outer_strip_area_right {n j:ℕ} (valid:j+1<2^n)
    (left:j*den n (j+1)≤2^n*(vertex n (j+1)).1)
    (right:2^n*(vertex n (j+2)).1≤(j+2)*den n (j+2)):2^n≤2*meshArea n (j+1):=by
  unfold meshArea
  rw [←Nat.mul_assoc]
  exact outer_strip (oriented n (j+1) valid) left right

theorem neighbor_area_bound {n i j:ℕ} (hi:i<2^n) (hj:j<2^n)
    (adj:i+1=j ∨ j+1=i):meshArea n j≤(n+1)^2*meshArea n i:=by
  have prod {a b c d:ℕ} (A:a≤(n+1)*c) (B:b≤(n+1)*d):a*b≤(n+1)^2*(c*d):=by
    calc a*b≤((n+1)*c)*((n+1)*d):=Nat.mul_le_mul A B
         _ = _:=by ring
  rcases adj with rfl|rfl
  · exact prod (ratio n i hi).1 (ratio n (i+1) hj).1
  · exact prod (ratio n j hj).2 (ratio n (j+1) hi).2

theorem address_area_eq {x:ℝ} (xp:0≤x) (xu:x<1) (n:ℕ):
    rayArea (bit x) n=meshArea n (address x n):=by
  unfold rayArea;rw [pair_address xp xu];rfl


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
def LeftOuter (f:ℝ→ℝ) (x:ℝ):Prop:=∀ y∈Ioo (5/12:ℝ) x,f y<y
def RightOuter (f:ℝ→ℝ) (x:ℝ):Prop:=∀ y∈Ioo x (3/7:ℝ),y<f y

theorem extremal_outer {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      LeftOuter f l ∧ RightOuter f u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  obtain ⟨l,u,wl,wu,fl,fu,_,_,bound⟩:=extremal_exponents hf
  obtain ⟨a,b⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  refine ⟨l,u,wl,wu,fl,fu,?_,?_,bound⟩
  · rintro y ⟨ay,yl⟩
    by_contra! bad
    obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num) (by linarith [wl.2]) ay.le a.le bad
    exact (not_le_of_gt yl) ((bound z ⟨hz.1,hz.2.trans (yl.trans wl.2).le⟩ fz).1.trans hz.2)
  · rintro y ⟨uy,yb⟩
    by_contra! bad
    obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith [wu.1]) (by norm_num) yb.le bad b.le
    exact (not_le_of_gt uy) (hz.1.trans (bound z ⟨(wu.1.trans uy).le.trans hz.1,hz.2⟩ fz).2)

theorem outer_indices {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) {n:ℕ} (large:16≤n):
    let i:=address x n; (0 < i) ∧ i+2≤2^n ∧ (5/12:ℝ) < ((i:ℝ)-1)/2^n ∧ ((i:ℝ)+2)/2^n < 3/7:=by
  obtain ⟨y,hy,eq,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf win fx
  obtain ⟨_,_,l,r⟩:=MinkowskiSeparation.Witnesses.precell hf hy hit
  change x=MinkowskiSeparation.Witnesses.pre y at eq
  rw [←eq] at l r
  have P:(65536:ℝ)≤2^n:=by
    simpa only [show (2:ℝ)^16=65536 by norm_num] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) large)
  have pp:0<(2:ℝ)^n:=by positivity
  let i:=address x n
  obtain ⟨L,R⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at R
  have xl:5/12+(1/1000:ℝ)≤x:=by linarith only [l]
  have xr:x+(1/1000:ℝ)≤3/7:=by linarith only [r]
  have le:(5/12:ℝ)*2^n<(i:ℝ)-1:=by nlinarith only [mul_le_mul_of_nonneg_left xl pp.le,P,R]
  have ge:(i:ℝ)+2<(3/7:ℝ)*2^n:=by nlinarith only [mul_le_mul_of_nonneg_left xr pp.le,P,L]
  refine ⟨?_,?_,(lt_div_iff₀ pp).mpr le,(div_lt_iff₀ pp).mpr ge⟩
  · exact_mod_cast (by linarith only [le,pp] : (0:ℝ) < i)
  · exact_mod_cast (by linarith only [ge,pp] : (i:ℝ)+2≤2^n)

theorem leftSignAt {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (side:LeftOuter f x) {n j:ℕ} (sz:j≤2^n)
    (ltx:(j:ℝ)/2^n<x) (above:5/12<(j:ℝ)/2^n):j*den n j≤2^n*(vertex n j).1:=by
  obtain ⟨dom,ev⟩:=mesh_value hf sz
  have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have lo:5/12<point n j:=by
    by_contra! no
    have step:=Orbit.increasing hf dom (by norm_num : (5/12:ℝ)∈Icc 0 1) no
    rw [ev] at step
    linarith only [step,above,(MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).1]
  have hi:point n j<x:=by
    by_contra! no
    have step:=Orbit.increasing hf xdom dom no
    rw [fx,ev] at step
    exact (not_le_of_gt ltx) step
  have sign:=side _ ⟨lo,hi⟩
  rw [ev] at sign
  have h: (j:ℝ)*(vertex n j).2≤2^n*(vertex n j).1:=by
    simpa only [mul_comm ((vertex n j).1:ℝ)] using
      (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^n) (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2)).mp sign.le
  unfold den;exact_mod_cast h

theorem rightSignAt {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (side:RightOuter f x) {n j:ℕ} (sz:j≤2^n)
    (gtx:x<(j:ℝ)/2^n) (below:(j:ℝ)/2^n<3/7):2^n*(vertex n j).1≤j*den n j:=by
  obtain ⟨dom,ev⟩:=mesh_value hf sz
  have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have hi:point n j<3/7:=by
    by_contra! no
    have step:=Orbit.increasing hf (by norm_num : (3/7:ℝ)∈Icc 0 1) dom no
    rw [ev] at step
    linarith only [step,below,(MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).2]
  have lo:x<point n j:=by
    by_contra! no
    have step:=Orbit.increasing hf dom xdom no
    rw [fx,ev] at step
    exact (not_le_of_gt gtx) step
  have sign:=side _ ⟨lo,hi⟩
  rw [ev] at sign
  have h: (2:ℝ)^n*(vertex n j).1≤j*(vertex n j).2:=by
    simpa only [mul_comm ((vertex n j).1:ℝ)] using
      (div_le_div_iff₀ (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2) (by positivity : 0<(2:ℝ)^n)).mp sign.le
  unfold den;exact_mod_cast h

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
theorem outer_area_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (large:16≤n):2^n≤2*(n+1)^2*rayArea (bit x) n:=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨ip,fit,low,high⟩:=outer_indices hf half win fx large
  change 0 < i at ip
  change i+2≤2^n at fit
  have P:0<(2:ℝ)^n:=by positivity
  obtain ⟨l,r⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at l
  change (2:ℝ)^n*x<(i:ℝ)+1 at r
  have exp_:ExponentAtMostTwo x:=by
    rcases side with s|s
    · exact exponent_left hf half fx win.1 (fun _ a b=>(s _ ⟨a,b⟩).le)
    · exact exponent_right hf half fx win.2 (fun _ a b=>(s _ ⟨a,b⟩).le)
  have valid:=normal_cell_of_exponent hf win fx exp_ n
  change normalCell n i at valid
  have near:∃ j:ℕ,j<2^n ∧ (i+1=j ∨ j+1=i) ∧ 2^n≤2*meshArea n j:=by
    rcases side with outer|outer
    · let j:=i-1
      have succ:j+1=i:=by dsimp [j];omega
      have J:(j:ℝ)=(i:ℝ)-1:=by dsimp [j];rw [Nat.cast_sub ip,Nat.cast_one]
      have below:(j:ℝ)/2^n<x:=(div_lt_iff₀ P).mpr (by rw [J];linarith only [l,mul_comm x ((2:ℝ)^n)])
      have sign:=leftSignAt hf half fx outer (show j≤2^n by omega) below (by simpa only [J] using low)
      have overlap:=valid.2.2.2.1
      rw [mul_comm (vertex n i).1] at overlap
      refine ⟨j,by omega,Or.inr succ,outer_strip_area (by omega) sign ?_⟩
      simpa only [succ,show j+2=i+1 by omega,den] using overlap
    · have above:x<((i+2:ℕ):ℝ)/2^n:=(lt_div_iff₀ P).mpr (by push_cast;linarith only [r,mul_comm x ((2:ℝ)^n)])
      have sign:=rightSignAt hf half fx outer fit above (by simpa only [Nat.cast_add,Nat.cast_ofNat] using high)
      have overlap:=valid.2.2.2.2.1
      rw [mul_comm (vertex n (i+1)).1] at overlap
      exact ⟨i+1,by omega,Or.inl rfl,outer_strip_area_right (by omega) overlap sign⟩
  obtain ⟨j,sz,adj,area⟩:=near
  have bound:=neighbor_area_bound (show i<2^n by omega) sz adj
  rw [address_area_eq half.1.le (by linarith [half.2])]
  change 2^n≤2*(n+1)^2*meshArea n i
  calc 2^n≤2*meshArea n j:=area
       _ ≤ 2*((n+1)^2*meshArea n i):=Nat.mul_le_mul_left _ bound
       _ = _:=by ring


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
def outerCell (left:Bool) (n i:ℕ):Prop:=normalCell n i ∧ (16≤n →
    2^n≤2*(n+1)^2*meshArea n i ∧
    if left then (i-1)*den n (i-1)≤2^n*(vertex n (i-1)).1
    else 2^n*(vertex n (i+2)).1≤(i+2)*den n (i+2))
instance (l:Bool) (n i:ℕ):Decidable (outerCell l n i):=by unfold outerCell;infer_instance


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
theorem outer_cell_of_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:Bool)
    (out:if side then LeftOuter f x else RightOuter f x) (n:ℕ):outerCell side n (address x n):=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have either:LeftOuter f x ∨ RightOuter f x:=by cases side <;> simp_all
  have exp_:ExponentAtMostTwo x:=by
    rcases either with l|u
    · exact exponent_left hf half fx win.1 (fun _ a b=>(l _ ⟨a,b⟩).le)
    · exact exponent_right hf half fx win.2 (fun _ a b=>(u _ ⟨a,b⟩).le)
  refine ⟨normal_cell_of_exponent hf win fx exp_ n,fun large=>⟨?_,?_⟩⟩
  · rw [←address_area_eq half.1.le (by linarith [half.2])]
    exact outer_area_floor hf win fx either large
  obtain ⟨ip,sz,low,high⟩:=outer_indices hf half win fx large
  change 0 < i at ip;change i+2≤2^n at sz
  obtain ⟨L,U⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at U
  have P:0<(2:ℝ)^n:=by positivity
  cases side with
  | false=>
    simp only [Bool.false_eq_true,if_false] at out ⊢
    apply rightSignAt hf half fx out sz
    · apply (lt_div_iff₀ P).mpr;push_cast;linarith only [U,mul_comm x ((2:ℝ)^n)]
    · simpa only [Nat.cast_add,Nat.cast_ofNat] using high
  | true=>
    simp only [if_true] at out ⊢
    apply leftSignAt hf half fx out (show i-1≤2^n by omega)
    · apply (div_lt_iff₀ P).mpr;rw [Nat.cast_sub ip,Nat.cast_one];linarith only [L,mul_comm x ((2:ℝ)^n)]
    · simpa only [Nat.cast_sub ip,Nat.cast_one] using low


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
theorem denominator_triangle (n k:ℕ):
    den n k≤den n (k+1)+den n (k+2) ∧ den n (k+2)≤den n k+den n (k+1):=by
  induction n generalizing k with
  | zero=>
    have unit (j:ℕ):den 0 j=1:=by simp [den,vertex];split <;> rfl
    simp only [unit];decide
  | succ n ih=>
    let j:=k/2
    rcases Nat.mod_two_eq_zero_or_one k with e|o
    · have eq:k=2*j:=by dsimp [j];omega
      rw [eq,Fourfold.den_even,Fourfold.den_mid,show 2*j+2=2*(j+1) by omega,Fourfold.den_even]
      omega
    · have eq:k=2*j+1:=by dsimp [j];omega
      have z:=ih j
      rw [eq,Fourfold.den_mid,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,
        show 2*j+1+2=2*(j+1)+1 by omega,Fourfold.den_mid]
      rw [show j+1+1=j+2 by omega]
      omega


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
theorem sided_neighbor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n):
    let i:=address x n; 2^n≤2*meshArea n (if v then i+1 else i-1):=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨pos,sz,_,_⟩:=outer_indices hf half win fx late
  cases v with
  | false=>
    have h:=outer_cell_of_side hf win fx true out n
    have s:=(h.2 late).2
    simp only [if_true] at s
    have R:=h.1.2.2.2.1
    rw [mul_comm (vertex n (address x n)).1] at R
    have eq:address x n-1+1=address x n:=by omega
    apply outer_strip_area (by omega) s
    simpa only [eq,show address x n-1+2=address x n+1 by omega,den] using R
  | true=>
    have h:=outer_cell_of_side hf win fx false out n
    have s:=(h.2 late).2
    simp only [Bool.false_eq_true,if_false] at s
    have L:=h.1.2.2.2.2.1
    rw [mul_comm (vertex n (address x n+1)).1] at L
    exact outer_strip_area_right (by omega) L s

theorem sided_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n):
    let p:=pair (bit x) n
    2^n≤2*(if v then p.2 else p.1)*(p.1+p.2):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨pos,_,_,_⟩:=outer_indices hf half win fx late
  have near:=sided_neighbor hf win fx v out late
  dsimp only at near ⊢
  rw [pair_address half.1.le (by linarith [half.2])]
  let i:=address x n
  cases v with
  | false=>
    have eq:i-1+1=i:=by dsimp[i];omega
    have end_:i-1+2=i+1:=by omega
    have tri:den n (i-1)≤den n i+den n (i+1):=by simpa only [eq,end_] using (denominator_triangle n (i-1)).1
    change 2^n≤2*(den n (i-1)*den n (i-1+1)) at near
    change 2^n≤2*den n i*(den n i+den n (i+1))
    rw [eq,mul_comm (den n (i-1)),←Nat.mul_assoc] at near
    exact near.trans (Nat.mul_le_mul_left _ tri)
  | true=>
    change 2^n≤2*(den n (i+1)*den n (i+2)) at near
    change 2^n≤2*den n (i+1)*(den n i+den n (i+1))
    rw [←Nat.mul_assoc] at near
    exact near.trans (Nat.mul_le_mul_left _ (denominator_triangle n i).2)


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
def clearsRational (n i p q:ℕ):Prop:=
  let M:=2^n
  let k:=(fibonacciAge q+4)*q
  M+k*(i*q)≤k*(M*p) ∨ M+k*(M*p)≤k*((i+1)*q)

theorem separated_cell {x:ℝ} (xp:0≤x) (sep:Separated x) {p q:ℕ}
    (pp:0<p) (pq:p<q) (co:p.Coprime q) (win:5*q<12*p ∧ 7*p<3*q) (n:ℕ):
    clearsRational n (address x n) p q:=by
  let i:=address x n
  let t:=fibonacciAge q+4
  have qp:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  have mpos:0<(2:ℝ)^n:=by positivity
  have lo:5*(q:ℝ)<12*p:=by exact_mod_cast win.1
  have hi:7*(p:ℝ)<3*q:=by exact_mod_cast win.2
  have w:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7):=⟨(lt_div_iff₀ qp).mpr (by linarith only [lo]),(div_lt_iff₀ qp).mpr (by linarith only [hi])⟩
  have info:=sep p q pp pq co w
  have realt:(t:ℝ)=(fibonacciAge q:ℝ)+4:=by dsimp[t];push_cast;rfl
  rw [←realt] at info
  obtain ⟨L,R⟩:=cell_address xp n
  change (i:ℝ)≤2^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at R
  have cancel:((p:ℝ)/q)*q=p:=div_mul_cancel₀ _ qp.ne'
  have fL:=mul_le_mul_of_nonneg_right L (show 0≤(t:ℝ)*q^2 by positivity)
  have fR:=mul_le_mul_of_nonneg_right R.le (show 0≤(t:ℝ)*q^2 by positivity)
  have eq:((p:ℝ)/q)*((t:ℝ)*q^2)*2^n=(t:ℝ)*q*p*2^n:=by field_simp
  by_cases h:x≤(p:ℝ)/q
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at info
    have A:=mul_le_mul_of_nonneg_right info mpos.le
    have C:(2:ℝ)^n+(t*q:ℝ)*(i*q)≤(t*q:ℝ)*(2^n*p):=by nlinarith only [A,eq,fL]
    left
    exact_mod_cast C
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at info
    have A:=mul_le_mul_of_nonneg_right info mpos.le
    have C:(2:ℝ)^n+(t*q:ℝ)*(2^n*p)≤(t*q:ℝ)*(((i:ℝ)+1)*q):=by nlinarith only [A,eq,fR]
    right
    exact_mod_cast C

theorem separated_on_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x):Separated x:=by
  obtain ⟨l,u,hl,hu,fl,fu,sl,su,bounds⟩:=extrema_fibonacci_separation hf
  obtain ⟨lx,xu⟩:=bounds x ⟨win.1.le,win.2.le⟩ fx
  rcases side with left|right
  · obtain lt|eq:=lt_or_eq_of_le lx
    · exact (not_lt_of_ge fl.ge (left l ⟨hl.1,lt⟩)).elim
    · exact eq ▸ sl
  · obtain lt|eq:=lt_or_eq_of_le xu
    · exact (not_lt_of_ge fu.le (right u ⟨lt,hu.2⟩)).elim
    · exact eq.symm ▸ su


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
def extremalCandidate (v:Bool) (n i:ℕ):Prop:=
  normalCell n i ∧
    (∀u:Fin (n+1),16≤u.val → let j:=i/2^(n-u.val)
      let a:=den u.val j;let b:=den u.val (j+1)
      2^u.val≤2*(if v then b else a)*(a+b)) ∧
    ∀q:Fin (n+1),∀p:Fin q.val,0<p.val → p.val.Coprime q.val →
      5*q.val<12*p.val → 7*p.val<3*q.val → clearsRational n i p.val q.val

instance (v:Bool) (n i:ℕ):Decidable (extremalCandidate v n i):=by
  unfold extremalCandidate clearsRational
  infer_instance

theorem candidate_on_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) (n:ℕ):extremalCandidate v n (address x n):=by
  have either:LeftOuter f x ∨ RightOuter f x:=by cases v <;> simp_all
  have xp:0≤x:=by linarith [win.1]
  have xu:x<1:=by linarith [win.2]
  have prev:=outer_cell_of_side hf win fx (!v) (by cases v <;> assumption) n
  refine ⟨prev.1,?_,?_⟩
  · intro u late
    have le_:u.val≤n:=by have z:=u.isLt;omega
    dsimp only
    rw [address_div xp le_]
    have z:=sided_prefix hf win fx v out late
    dsimp only at z
    rw [pair_address xp xu] at z
    exact z
  · intro q p pp co lo hi
    exact separated_cell xp (separated_on_side hf win fx either) pp p.isLt co ⟨lo,hi⟩ n


end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Bisection
open Chords.BirthFan
private def arithmeticPass (V:ℕ→ℕ→ℕ×ℕ) (v:Bool) (n i:ℕ):Prop:=
  let clean:=fun (n i:ℕ)=> i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
    (V n i).1*2^n≤(i+1)*(V n i).2 ∧ i*(V n (i+1)).2≤(V n (i+1)).1*2^n ∧
    ∀ a:Fin (n+1),3*a.val+4≤n → let v:=i/2^(n-(3*a.val+4));let u:=i/2^(n-a.val); 2^(2*a.val+4)*u<v ∧ v+1<2^(2*a.val+4)*(u+1)
  let age:=fibonacciAge
  let pass:=fun (v:Bool) (n i:ℕ)=>clean n i ∧
    (∀u:Fin (n+1),16≤u.val → let j:=i/2^(n-u.val);let a:=(V u.val j).2;let b:=(V u.val (j+1)).2
      2^u.val≤2*(if v then b else a)*(a+b)) ∧
    ∀q:Fin (n+1),∀p:Fin q.val,0<p.val → p.val.Coprime q.val → 5*q.val<12*p.val → 7*p.val<3*q.val →
      let M:=2^n; let k:=(age q.val+4)*q.val
      M+k*(i*q.val)≤k*(M*p.val) ∨ M+k*(M*p.val)≤k*((i+1)*q.val)
  pass v n i

private theorem project_candidate {v:Bool} {n i:ℕ} (h:extremalCandidate v n i):arithmeticPass vertexCode v n i:=by
  rw [show vertexCode=vertex by funext n i;exact vertexCode_eq n i]
  exact h

end MinkowskiSeparation.MixedGrowth
open MinkowskiSeparation.MixedGrowth
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R1.H2:=by
  intro f hf
  obtain ⟨l,u,wl,wu,fl,fu,left,right,bound⟩:=extremal_outer hf
  have lp:0≤l:=by linarith [wl.1]
  have up:0≤u:=by linarith [wu.1]
  have lu:l≤u:=(bound l ⟨wl.1.le,wl.2.le⟩ fl).2
  refine ⟨l,u,lp,up,bound,?_⟩
  intro n
  refine ⟨address l n,address u n,Nat.floor_mono (mul_le_mul_of_nonneg_left lu (by positivity)),?_,?_,?_⟩
  · exact project_candidate (candidate_on_side hf wl fl false left n)
  · exact project_candidate (candidate_on_side hf wu fu true right n)
  · exact fun h hn=>⟨address_div lp hn,address_div up hn⟩
