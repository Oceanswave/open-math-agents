import OMAReductions.R_oeis_a048820_R1_H3_R15_H1_R1
/-! It suffices to check a fourfold denominator bound at reversals after at least five same-direction steps. The finite suffix enumeration and the implication to the parent have complete proofs. Credit: @Oceanswave. -/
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
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1


end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)

theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

def takeLeft (s:Box) : Prop := 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d)
instance (s:Box) : Decidable (takeLeft s):=by unfold takeLeft;infer_instance

def path : ℕ→Box
  | 0=>⟨520,1237,293,697,27549,65536⟩
  | n+1=>let s:=path n; if takeLeft s then s.left else s.right

def sibling (n:ℕ) := let s:=path n; if takeLeft s then 2*s.j+1 else 2*s.j
def bracket (n:ℕ) := cell (16+n) (path n).j
def discarded (n:ℕ) := cell (16+n+1) (sibling n)

theorem shape (n:ℕ) : path n=mesh (16+n) (path n).j ∧ (path n).j<2^(16+n):=by
  induction n with
  | zero=>exact ⟨by decide +kernel,by decide⟩
  | succ n ih=>
    let s:=path n
    have eq:s=mesh (16+n) s.j:=ih.1
    have size:s.j<2^(16+n):=ih.2
    change (if takeLeft s then s.left else s.right)=mesh (16+n+1) (if takeLeft s then s.left else s.right).j ∧
      (if takeLeft s then s.left else s.right).j<2^(16+n+1)
    split
    · change s.left=mesh (16+n+1) (2*s.j) ∧ 2*s.j<2^(16+n+1)
      rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩
    · change s.right=mesh (16+n+1) (2*s.j+1) ∧ 2*s.j+1<2^(16+n+1)
      rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩

def signed (s:Box) := s.j*s.b ≤ s.m*s.a ∧ s.m*s.c ≤ (s.j+1)*s.d

theorem signs (n:ℕ) : signed (path n):=by
  induction n with
  | zero=>unfold signed;decide +kernel
  | succ n ih=>
    let s:=path n
    obtain ⟨l,r⟩:=ih
    change s.j*s.b ≤ s.m*s.a at l
    change s.m*s.c ≤ (s.j+1)*s.d at r
    change signed (if takeLeft s then s.left else s.right)
    split <;> rename_i test
    · exact ⟨by dsimp [Box.left];nlinarith only [l],test⟩
    · exact ⟨(le_of_not_ge test),by dsimp [Box.right];nlinarith only [r]⟩

theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]

theorem split_union (n:ℕ):bracket (n+1) ∪ discarded n=bracket n:=by
  change cell (16+n+1) (if takeLeft (path n) then (path n).left else (path n).right).j ∪
    cell (16+n+1) (if takeLeft (path n) then 2*(path n).j+1 else 2*(path n).j)=_
  by_cases h:takeLeft (path n)
  · simpa only [if_pos h,Box.left,bracket] using children (16+n) (path n).j
  · simpa only [if_neg h,Box.right,bracket,union_comm] using children (16+n) (path n).j

theorem nested (n:ℕ) : bracket (n+1)⊆bracket n:=fun _ hz=>split_union n ▸ Or.inl hz
theorem seed (n:ℕ) : bracket n⊆cell 16 27549:=
  (antitone_nat_of_succ_le (f:=bracket) nested) (Nat.zero_le n)
theorem discarded_seed (n:ℕ) : discarded n⊆cell 16 27549:=
  fun _ hz=>seed n (split_union n ▸ Or.inr hz)

theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem bracket_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) :
    ∃ z∈bracket n,f z=z:=by
  let m:=16+n
  let i:=(path n).j
  let a:ℝ:=(i:ℝ)/2^m
  let b:ℝ:=((i:ℝ)+1)/2^m
  obtain ⟨form,size⟩:=shape n
  have cond:=signs n
  rw [form] at cond
  obtain ⟨l,r⟩:=cond
  change i*(vertex m i).2 ≤ 2^m*(vertex m i).1 at l
  change 2^m*(vertex m (i+1)).1 ≤ (i+1)*(vertex m (i+1)).2 at r
  have pm:0<(2:ℝ)^m:=by positivity
  have ap:0<((vertex m i).2:ℝ):=by exact_mod_cast positive m i
  have bp:0<((vertex m (i+1)).2:ℝ):=by exact_mod_cast positive m (i+1)
  have il:i<2^m:=size
  have ab:a ≤ b:=by dsimp [a,b];gcongr;linarith
  have na:0 ≤ a:=by dsimp [a];positivity
  have ob:b ≤ 1:=(div_le_one pm).mpr (by exact_mod_cast (show i+1 ≤ 2^m by omega))
  obtain ⟨pa,fa⟩:=mesh_value hf il.le
  obtain ⟨pb,fb⟩:=mesh_value hf (show i+1 ≤ 2^m by omega)
  have left:a ≤ point m i:=(div_le_div_iff₀ pm ap).mpr (by
    exact_mod_cast (by simpa only [Nat.mul_comm (2^m)] using l : i*(vertex m i).2 ≤ (vertex m i).1*2^m))
  have right:point m (i+1) ≤ b:=(div_le_div_iff₀ bp pm).mpr (by
    exact_mod_cast (by simpa only [Nat.mul_comm (2^m)] using r : (vertex m (i+1)).1*2^m ≤ (i+1)*(vertex m (i+1)).2))
  have fL:f a ≤ a:=(Orbit.increasing hf ⟨na,ab.trans ob⟩ pa left).trans_eq fa
  have fR:b ≤ f b:=by
    have q:=Orbit.increasing hf pb ⟨na.trans ab,ob⟩ right
    rw [fb,Nat.cast_add,Nat.cast_one] at q
    exact q
  exact MinkowskiLocalSlopes.Mesh.Orbit.between hf na ob ab fL fR

theorem canonical_exists {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    ∃ x:ℝ,f x=x ∧ ∀ n:ℕ,x∈bracket n:=by
  let C:=fun n=>{z∈bracket n | f z=z}
  have dom (n:ℕ):bracket n⊆Icc (0:ℝ) 1:=by
    intro x hx;obtain ⟨l,r⟩:=unit (seed n hx);exact ⟨l.le,by linarith⟩
  have cl (n:ℕ):IsClosed (C n):=
    (isClosed_Icc : IsClosed (bracket n)).isClosed_eq (hf.1.mono (dom n)) continuousOn_id
  have comp:IsCompact (C 0):=isCompact_Icc.of_isClosed_subset (cl 0) (fun _ h=>h.1 : C 0⊆bracket 0)
  obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n z hz=>⟨nested n hz.1,hz.2⟩) (fun n=>by obtain ⟨z,hz,fx⟩:=bracket_fixed hf n;exact ⟨z,hz,fx⟩) comp cl
  have holds:∀ n,x∈C n:=mem_iInter.mp hx
  exact ⟨x,(holds 0).2,fun n=>(holds n).1⟩
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem path_unique {x y:ℝ} (bx:∀ n,x∈bracket n) (by_:∀ n,y∈bracket n) : x=y:=by
  by_contra ne
  have p:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,large⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have mp:0<(2:ℝ)^(16+n):=by positivity
  obtain ⟨l,r⟩:=mem_cell.mp (bx n)
  obtain ⟨u,v⟩:=mem_cell.mp (by_ n)
  have lim:(2:ℝ)^(16+n)*|x-y|≤1:=by
    rw [←abs_of_nonneg mp.le,←abs_mul,mul_sub]
    apply abs_le.mpr
    exact ⟨by linarith only [l,v],by linarith only [r,u]⟩
  have grow:(2:ℝ)^n ≤ 2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge lim) ((div_lt_iff₀ p).mp (large.trans_le grow))

theorem disjoint_at_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fixed:f x=x) (n:ℕ) (chosen:x∈bracket (n+1)) : x∉discarded n:=by
  intro off
  let s:=path n
  let k:=16+n+1
  have pair:x∈cell k (2*s.j) ∧ x∈cell k (2*s.j+1):=by
    change x∈cell k (if takeLeft s then s.left else s.right).j at chosen
    change x∈cell k (if takeLeft s then 2*s.j+1 else 2*s.j) at off
    by_cases h:takeLeft s
    · simpa only [if_pos h,Box.left] using And.intro chosen off
    · simpa only [if_neg h,Box.right] using And.intro off chosen
  have lo:=(mem_cell.mp pair.2).1
  have hi:=(mem_cell.mp pair.1).2
  push_cast at lo hi
  have eq:x=((2*s.j+1:ℕ):ℝ)/2^k:=by
    apply (eq_div_iff (by positivity : (2:ℝ)^k≠0)).mpr
    push_cast
    linarith only [lo,hi,mul_comm x ((2:ℝ)^k)]
  exact Orbit.no_left_dyadic hf (unit (seed (n+1) chosen)) fixed k _ eq


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def encode (s:Box):Registers:=((s.b:ℤ),(s.d:ℤ),(s.m:ℤ)*s.a-(s.j:ℤ)*s.b,((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c)
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance

theorem encode_left (s:Box):encode s.left=left (encode s):=by
  simp only [encode,Box.left,left,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem encode_right (s:Box):encode s.right=right (encode s):=by
  simp only [encode,Box.right,right,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem signed_decision (s:Box):midpoint (encode s) ≤ 0 ↔ takeLeft s:=by
  have id:midpoint (encode s) = (2:ℤ)*s.m*((s.a:ℤ)+s.c)-(2*(s.j:ℤ)+1)*((s.b:ℤ)+s.d):=by
    simp only [encode,midpoint];ring
  rw [id,sub_nonpos];unfold takeLeft;norm_cast

theorem encode_path (n:ℕ):encode (path n)=registers n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change encode (if takeLeft (path n) then _ else _) = next (registers n)
    rw [←ih];unfold next
    simp only [signed_decision]
    split <;> first | exact encode_left _ | exact encode_right _

def denProduct (n:ℕ):ℤ:=(registers n).1*(registers n).2.1

end MinkowskiSeparation.Bisection
namespace MinkowskiLocalSlopes.Mesh.Blocks
structure Mtx where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
def Mtx.act (m : Mtx) (x : ℕ×ℕ) := (m.a*x.1+m.b*x.2,m.c*x.1+m.d*x.2)
def Mtx.goL (m : Mtx) : Mtx := ⟨m.a,m.b,m.a+m.c,m.b+m.d⟩
def Mtx.goR (m : Mtx) : Mtx := ⟨m.a+m.c,m.b+m.d,m.c,m.d⟩
def mat : ℕ→ℕ→Mtx
  | 0,_=>⟨1,0,0,1⟩
  | n+1,i=>let m:=mat n (i/2); if i%2=0 then m.goL else m.goR

def ds (n j : ℕ) := (den n j,den n (j+1))
private theorem pairL (n j : ℕ) : ds (n+1) (2*j)=((ds n j).1,(ds n j).1+(ds n j).2) := by
  simp [ds,den,even_vertex,odd_vertex,add]
private theorem pairR (n j : ℕ) : ds (n+1) (2*j+1)=((ds n j).1+(ds n j).2,(ds n j).2) := by
  simp [ds,den,show 2*j+1+1=2*(j+1) by omega,even_vertex,odd_vertex,add]

theorem at_block (w n j i : ℕ) (lim : i<2^w) :
    ds (n+w) (2^w*j+i)=(mat w i).act (ds n j) := by
  induction w generalizing i with
  | zero=>have z : i=0 := by simpa using lim
          subst i;simp [mat,Mtx.act]
  | succ w ih=>
    have bound : i/2<2^w := by rw [pow_succ] at lim;omega
    have step:=ih (i/2) bound
    have mult : 2^(w+1)*j=2*(2^w*j) := by rw [pow_succ];ring
    rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2) := by rw [mult];omega
      rw [id,Nat.add_succ,pairL,step,mat,if_pos e]
      simp [Mtx.act,Mtx.goL];ring
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2)+1 := by rw [mult];omega
      rw [id,Nat.add_succ,pairR,step,mat,if_neg (by omega)]
      simp [Mtx.act,Mtx.goR];ring


def area (n j:ℕ):=den n j*den n (j+1)

end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820
private theorem sizes (n:ℕ) : 0 < (path n).b ∧ (path n).b < (path n).m ∧
    0 < (path n).d ∧ (path n).d < (path n).m:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (fun s:Box=>0 < s.b ∧ s.b < s.m ∧ 0 < s.d ∧ s.d < s.m) (if takeLeft (path n) then _ else _)
    split <;> simp only [Box.left,Box.right] <;> omega

private theorem no_middle_eq (n:ℕ) :
    2*(path n).m*((path n).a+(path n).c)≠(2*(path n).j+1)*((path n).b+(path n).d):=by
  intro eq
  let s:=path n
  have sc:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have M:2*s.m=2^(16+n+1):=by rw [sc,pow_succ];omega
  have div:2^(16+n+1)∣(2*s.j+1)*(s.b+s.d):=by rw [←M,←eq];exact dvd_mul_right .. 
  have cop:(2^(16+n+1)).Coprime (2*s.j+1):=(Nat.coprime_two_left.mpr ⟨s.j,rfl⟩).pow_left _
  have small:=cop.dvd_of_dvd_mul_left div
  obtain ⟨bp,ub,dp,ud⟩:=sizes n
  have lim:=Nat.le_of_dvd (Nat.add_pos_left bp _) small
  change s.b < s.m at ub
  change s.d < s.m at ud
  change 2^(16+n) * 2 ≤ s.b+s.d at lim
  rw [←pow_succ,←M] at lim
  omega

theorem strict_signs (n:ℕ) : (path n).j*(path n).b < (path n).m*(path n).a ∧
    (path n).m*(path n).c < ((path n).j+1)*(path n).d:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    let s:=path n
    change (fun t:Box=>t.j*t.b < t.m*t.a ∧ t.m*t.c < (t.j+1)*t.d) (if takeLeft s then _ else _)
    have neq:=no_middle_eq n
    change 2*s.m*(s.a+s.c)≠(2*s.j+1)*(s.b+s.d) at neq
    obtain ⟨l,r⟩:=ih
    change s.j*s.b < s.m*s.a at l
    change s.m*s.c < (s.j+1)*s.d at r
    split <;> rename_i dir
    · change 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d) at dir
      exact ⟨by dsimp [Box.left];nlinarith only [l],lt_of_le_of_ne dir neq⟩
    · exact ⟨lt_of_not_ge dir,by dsimp [Box.right];nlinarith only [r]⟩

def area (s:Registers):ℤ:=s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1
theorem area_next (s:Registers):area (next s)=2*area s:=by
  rcases s with ⟨b,d,l,h⟩
  unfold next;split <;> dsimp [area,left,right,midpoint] <;> ring
theorem area_along_path (n:ℕ):area (registers n)=(2:ℤ)^(16+n):=by
  induction n with
  | zero=>decide
  | succ n ih=>change area (next (registers n))=_;rw [area_next,ih,←Nat.add_assoc,pow_succ];ring

theorem den_positive (n:ℕ):0 < (registers n).1 ∧ 0 < (registers n).2.1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change 0 < (next (registers n)).1 ∧ 0 < (next (registers n)).2.1
    unfold next
    split <;> dsimp only [left,right] <;> omega


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
def pathArea (n:ℕ):ℕ:=(path n).b*(path n).d

theorem area_cast (n:ℕ):(pathArea n:ℤ)=denProduct n:=by
  rw [denProduct,←encode_path];simp only [pathArea,Nat.cast_mul,encode]

theorem path_area_index (n:ℕ):pathArea n=Blocks.area (16+n) (path n).j:=by
  have h:=shape n
  let i:=(path n).j
  change (path n).b*(path n).d=Blocks.area (16+n) i
  have eq:path n=mesh (16+n) i:=h.1
  rw [eq];rfl

private theorem parent_index (n:ℕ):(path (n+1)).j/2=(path n).j:=by
  change (if takeLeft (path n) then (path n).left else (path n).right).j/2=(path n).j
  split <;> simp only [Box.left,Box.right] <;> omega

theorem path_ancestor (n t:ℕ):(path (n+t)).j/2^t=(path n).j:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [pow_succ,Nat.mul_comm (2^t) 2,←Nat.div_div_eq_div_mul,←Nat.add_assoc,parent_index,ih]


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth
def strong (n:ℕ):Prop:=4*2^(16+n)<pathArea n
instance (n:ℕ):Decidable (strong n):=by unfold strong;infer_instance

def tailWord (n w:ℕ):ℕ:=(path n).j%2^w


end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth

def dominates (m k:Mtx) (T:ℕ):Bool:=
  decide (T*(k.a*k.c) ≤ m.a*m.c ∧ T*(k.a*k.d+k.b*k.c) ≤ m.a*m.d+m.b*m.c ∧ T*(k.b*k.d) ≤ m.b*m.d)

theorem dominates_sound {m k:Mtx} {T:ℕ} (yes:dominates m k T=true) (p q:ℕ):
    T*((k.act (p,q)).1*(k.act (p,q)).2) ≤ (m.act (p,q)).1*(m.act (p,q)).2:=by
  obtain ⟨x,y,z⟩:=of_decide_eq_true yes
  dsimp only [Mtx.act]
  nlinarith only [Nat.mul_le_mul_right (p^2) x,Nat.mul_le_mul_right (p*q) y,Nat.mul_le_mul_right (q^2) z]

private theorem word_area (a h:ℕ) :
    pathArea (a+h)=let v:=(mat h (tailWord (a+h) h)).act (ds (16+a) (path a).j);v.1*v.2:=by
  let j:=(path (a+h)).j
  have prev:j/2^h=(path a).j:=path_ancestor a h
  have exactIndex:2^h*(path a).j+tailWord (a+h) h=j:=by rw [←prev];exact Nat.div_add_mod j _
  have pair:=at_block h (16+a) (path a).j (tailWord (a+h) h) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [exactIndex,show 16+a+h=16+(a+h) by omega] at pair
  rw [path_area_index]
  change (ds (16+(a+h)) j).1*(ds (16+(a+h)) j).2=_
  rw [pair]

theorem word_prefix (a h k:ℕ) (small:k ≤ h):
    tailWord (a+h) h/2^(h-k)=tailWord (a+k) k:=by
  have po:2^h=2^(h-k)*2^k:=by rw [←pow_add,Nat.sub_add_cancel small]
  have anc:(path (a+h)).j/2^(h-k)=(path (a+k)).j:=by
    simpa only [show a+k+(h-k)=a+h by omega] using path_ancestor (a+k) (h-k)
  unfold tailWord;rw [po,Nat.mod_mul_right_div_self,anc]

def prefixTest (h i:ℕ):Bool:=(List.range h).all (fun k=>
  !(dominates (mat h i) (mat k (i/2^(h-k))) (2^(h-k))))

theorem prefix_first {n:ℕ} (bad:¬strong n) (earlier:∀ m<n,strong m) {h:ℕ} (len:h≤n):
    prefixTest h (tailWord n h)=true:=by
  apply List.all_eq_true.mpr
  intro k hk
  have lt:k<h:=List.mem_range.mp hk
  let a:=n-h
  have split_:a+h=n:=by dsimp only [a];omega
  rw [show n=a+h from split_.symm]
  rw [word_prefix a h k lt.le]
  cases condition:dominates (mat h (tailWord (a+h) h)) (mat k (tailWord (a+k) k)) (2^(h-k)) with
  | false=>rfl
  | true=>
    have z:=dominates_sound condition (ds (16+a) (path a).j).1 (ds (16+a) (path a).j).2
    have bound:2^(h-k)*pathArea (a+k) ≤ pathArea (a+h):=by rw [word_area a k,word_area a h];exact z
    have prev:=earlier (a+k) (by omega)
    unfold strong at bad prev
    have lower:=Nat.mul_lt_mul_of_pos_left prev (Nat.two_pow_pos (h-k))
    rw [←Nat.mul_left_comm,←pow_add,show h-k+(16+(a+k))=16+n by omega] at lower
    rw [split_] at bound
    exact (bad (lower.trans_le bound)).elim

end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth
def frontier (keep:ℕ→ℕ→Bool) : ℕ→List ℕ
  | 0=>[0]
  | h+1=>((frontier keep h).flatMap fun j=>[j,j+2^h]).filter (keep (h+1))

theorem frontier_complete (keep:ℕ→ℕ→Bool) {h i:ℕ} (sz:i<2^h)
    (all:∀ k:ℕ,0<k → k≤h → keep k (i%2^k)=true):i∈frontier keep h:=by
  induction h generalizing i with
  | zero=>
    have eq:i=0:=by simpa using sz
    simp [frontier,eq]
  | succ h ih=>
    let j:=i%2^h
    have jp:j<2^h:=Nat.mod_lt _ (Nat.two_pow_pos _)
    have inJ:j∈frontier keep h:=ih jp (by
      intro k pos up
      dsimp only [j];rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 up)]
      exact all k pos (by omega))
    have pair:i=j ∨ i=j+2^h:=by
      rw [pow_succ] at sz
      have eq:=Nat.div_add_mod i (2^h)
      have d:i/2^h < 2:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
      have twoCases (m:ℕ) (v:m<2):m=0 ∨ m=1:=by omega
      rcases twoCases _ d with z|o
      · left;dsimp only [j];simpa [z] using eq.symm
      · right;dsimp only [j];rw [o,Nat.mul_one] at eq;omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j,inJ,by simp only [List.mem_cons,List.not_mem_nil,or_false];exact pair⟩,?_⟩
    simpa only [Nat.mod_eq_of_lt sz] using all (h+1) (Nat.succ_pos _) le_rfl


def rejectFive (h i:ℕ):Bool:=prefixTest h i && decide (h≠5 ∨ (i≠0 ∧ i≠31))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem empty_seventeen : frontier rejectFive 17=[]:=by decide +kernel

theorem five_equal_at_first {n:ℕ} (enough:17≤n) (bad:¬strong n) (earlier:∀ m<n,strong m):
    tailWord n 5=0 ∨ tailWord n 5=31:=by
  by_contra! both
  let i:=tailWord n 17
  have bound:i<2^17:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have huh:i∈frontier rejectFive 17:=frontier_complete rejectFive bound (by
    intro k _ len
    have eq:i%2^k=tailWord n k:=Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 len)
    rw [eq,rejectFive,Bool.and_eq_true]
    refine ⟨prefix_first bad earlier (by omega),decide_eq_true ?_⟩
    by_cases same:k=5
    · subst k;exact Or.inr both
    · exact Or.inl same)
  rw [empty_seventeen] at huh
  contradiction


end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth
def goesLeft (n:ℕ):Bool:=decide (takeLeft (path n))
def sidePair (leftward:Bool) (s:Registers):ℤ×ℤ:=
  if leftward then (s.1,s.2.2.1) else (s.2.1,s.2.2.2)

theorem offset_bounds (n:ℕ) (side:Bool):
    0 < (sidePair side (registers n)).2 ∧ (sidePair side (registers n)).2 < (sidePair side (registers n)).1:=by
  let s:=registers n
  have a:0 < s.2.2.1:=by
    change 0 < (registers n).2.2.1
    rw [←encode_path]
    change 0 < ((path n).m:ℤ)*(path n).a-((path n).j:ℤ)*(path n).b
    apply sub_pos.mpr;exact_mod_cast (strict_signs n).1
  have h:0 < s.2.2.2:=by
    change 0 < (registers n).2.2.2
    rw [←encode_path]
    change 0 < (((path n).j:ℤ)+1)*(path n).d-((path n).m:ℤ)*(path n).c
    apply sub_pos.mpr;exact_mod_cast (strict_signs n).2
  have ar:=area_along_path n
  change s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1=(2:ℤ)^(16+n) at ar
  have pos:0 < (2:ℤ)^(16+n):=by positivity
  obtain ⟨bp,dp⟩:=den_positive n
  change 0 < s.1 at bp
  change 0 < s.2.1 at dp
  cases side
  · refine ⟨h,?_⟩;change s.2.2.2<s.2.1
    by_contra! bad
    nlinarith only [ar,pos,mul_le_mul_of_nonneg_left bad bp.le,mul_nonneg dp.le a.le]
  · refine ⟨a,?_⟩;change s.2.2.1<s.1
    by_contra! bad
    nlinarith only [ar,pos,mul_le_mul_of_nonneg_left bad dp.le,mul_nonneg bp.le h.le]

private theorem step_pair (n:ℕ):let u:=sidePair (goesLeft n) (registers n)
    sidePair (goesLeft n) (registers (n+1))=(u.1,2*u.2):=by
  have eq:midpoint (registers n) ≤ 0 ↔ takeLeft (path n):=by rw [←encode_path];exact signed_decision _
  change sidePair (goesLeft n) (next (registers n))=_
  by_cases h:takeLeft (path n)
  · simp [goesLeft,h,next,eq.mpr h,sidePair,left]
  · have neg:¬midpoint (registers n) ≤ 0:=fun w=>h (eq.mp w)
    simp [goesLeft,h,next,neg,sidePair,right]

theorem direction_changes (n:ℕ) (side:Bool):∃ t:ℕ,goesLeft (n+t)≠side:=by
  by_contra! stays
  let p:=sidePair side (registers n)
  have run (t:ℕ):sidePair side (registers (n+t))=(p.1,(2:ℤ)^t*p.2):=by
    induction t with
    | zero=>simp [p]
    | succ t ih=>
      have step:=step_pair (n+t)
      dsimp only at step;rw [stays t,ih] at step
      rw [←Nat.add_assoc,step,pow_succ];simp only;congr 1 <;> ring
  obtain ⟨t,big⟩:=pow_unbounded_of_one_lt p.1 (by norm_num : (1:ℤ)<2)
  have small:=(offset_bounds (n+t) side).2
  rw [run] at small
  have one:1 ≤ p.2:=(offset_bounds n side).1
  have mul: (2:ℤ)^t ≤ 2^t*p.2:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0≤(2:ℤ)^t by positivity)
  exact (not_lt_of_ge (mul.trans small.le)) big

def sameFive (n:ℕ) (side:Bool):Prop:=tailWord n 5=if side then 0 else 31

private theorem order_of_five (n:ℕ):
    (sameFive n true → (path n).b ≤ (path n).d) ∧ (sameFive n false → (path n).d ≤ (path n).b):=by
  cases n with
  | zero=>unfold sameFive tailWord;decide +kernel
  | succ k=>
    unfold sameFive tailWord
    rw [path];split <;> simp only [Box.left,Box.right,if_true,if_false,Bool.false_eq_true] <;> norm_num <;> omega

theorem continue_five {n:ℕ} {side:Bool} (five:sameFive n side) (dir:goesLeft n=side) (weak:¬strong n):
    sameFive (n+1) side ∧ ¬strong (n+1):=by
  have scale:4*2^(16+(n+1))=2*(4*2^(16+n)):=by rw [←Nat.add_assoc,pow_succ];ring
  have old:pathArea n ≤ 4*2^(16+n):=le_of_not_gt weak
  cases side
  · have h:¬takeLeft (path n):=by simpa [goesLeft] using dir
    have ord:=(order_of_five n).2 five
    change (path n).j%32=31 at five
    constructor
    · change (path (n+1)).j%32=31
      rw [path,if_neg h];change (2*(path n).j+1)%32=31;omega
    · apply not_lt_of_ge
      rw [scale]
      apply le_trans _ (Nat.mul_le_mul_left 2 old)
      unfold pathArea;rw [path,if_neg h]
      dsimp only [Box.right];nlinarith only [Nat.mul_le_mul_right (path n).d ord]
  · have h:takeLeft (path n):=by simpa [goesLeft] using dir
    have ord:=(order_of_five n).1 five
    change (path n).j%32=0 at five
    constructor
    · change (path (n+1)).j%32=0
      rw [path,if_pos h];change (2*(path n).j)%32=0;omega
    · apply not_lt_of_ge
      rw [scale]
      apply le_trans _ (Nat.mul_le_mul_left 2 old)
      unfold pathArea;rw [path,if_pos h]
      dsimp only [Box.left];nlinarith only [Nat.mul_le_mul_right (path n).b ord]

theorem path_direction (n:ℕ):goesLeft n=decide (midpoint (registers n) ≤ 0):=by
  rw [←encode_path];simp only [goesLeft,signed_decision]


end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth

def unbalanced (s:Registers) (side:Bool):Prop:=
  if side then 5*s.1 < s.2.1 else 5*s.2.1 < s.1

private theorem den_path (n:ℕ):((registers n).1,(registers n).2.1)=
    (((ds (16+n) (path n).j).1:ℤ),((ds (16+n) (path n).j).2:ℤ)):=by
  rw [←encode_path]
  let i:=(path n).j
  change ((↑(path n).b:ℤ),(↑(path n).d:ℤ))=((↑(ds (16+n) i).1:ℤ),(↑(ds (16+n) i).2:ℤ))
  have eq:path n=mesh (16+n) i:=(shape n).1
  rw [eq];rfl

theorem five_ratio {n:ℕ} (size:5≤n) (side:Bool) (five:sameFive n side):unbalanced (registers n) side:=by
  let a:=n-5
  have part:a+5=n:=by dsimp [a];omega
  let i:=(path a).j
  let j:=(path n).j
  let k:=j%32
  have former:j/32=i:=by simpa only [j,i,part,show (2:ℕ)^5=32 by decide] using path_ancestor a 5
  have combine:2^5*i+k=j:=by rw [←former];exact Nat.div_add_mod j 32
  have m:=at_block 5 (16+a) i k (Nat.mod_lt j (by decide))
  rw [combine,show 16+a+5=16+n by omega] at m
  have reg:=den_path n
  have bp:0<(ds (16+a) i).1:=positive _ _
  have dp:0<(ds (16+a) i).2:=positive _ _
  change ((registers n).1,(registers n).2.1)=((↑(ds (16+n) j).1:ℤ),(↑(ds (16+n) j).2:ℤ)) at reg
  rw [m] at reg
  cases side
  · change k=31 at five
    rw [five,show mat 5 31=⟨1,5,0,1⟩ by decide] at reg
    simp only [Mtx.act,one_mul,zero_mul,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq] at reg
    change 5*(registers n).2.1 < (registers n).1
    omega
  · change k=0 at five
    rw [five,show mat 5 0=⟨1,0,5,1⟩ by decide] at reg
    simp only [Mtx.act,one_mul,zero_mul,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq] at reg
    change 5*(registers n).1 < (registers n).2.1
    omega

def switchTarget (n:ℕ):Prop:=∃ side:Bool,unbalanced (registers n) side ∧ goesLeft n≠side

theorem weak_at_switch {n:ℕ} (_late:4096≤n) (weak:¬strong n)
    (initial:∀ i<4096,strong i):∃ j:ℕ,4096≤j ∧ switchTarget j ∧ ¬strong j:=by
  have ex:∃ m:ℕ,¬strong m:=⟨n,weak⟩
  let m:=Nat.find ex
  have bad:¬strong m:=Nat.find_spec ex
  have after:4096 ≤ m:=by by_contra! early;exact bad (initial m early)
  have first:∀ k < m,strong k:=by intro k lt;exact not_not.mp (Nat.find_min ex lt)
  have word:=five_equal_at_first (by omega : 17 ≤ m) bad first
  have sideExists:∃ s:Bool,sameFive m s:=word.elim (fun z=>⟨true,z⟩) (fun o=>⟨false,o⟩)
  obtain ⟨s,five⟩:=sideExists
  have changes:=direction_changes m s
  let t:=Nat.find changes
  have earlier (j:ℕ) (lt:j<t):goesLeft (m+j)=s:=not_not.mp (Nat.find_min changes lt)
  have travel (j:ℕ) (up:j≤t):sameFive (m+j) s ∧ ¬strong (m+j):=by
    induction j with
    | zero=>exact ⟨five,bad⟩
    | succ j ih=>
      obtain ⟨old,poor⟩:=ih (by omega)
      exact continue_five old (earlier j (by omega)) poor
  obtain ⟨end_,small⟩:=travel t le_rfl
  exact ⟨m+t,by omega,⟨s,five_ratio (by omega) s end_,Nat.find_spec changes⟩,small⟩

end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Bisection.Fourfold
private def initialCheck : ℕ→ℤ→Registers→Bool
  | 0,_,_=>true
  | k+1,p,s=>decide (4*p < s.1*s.2.1) && initialCheck k (2*p) (next s)
private theorem initial_sound (k a:ℕ) (h:initialCheck k ((2:ℤ)^(16+a)) (registers a)=true) (i:ℕ) (ai:a ≤ i) (ik:i < a+k):
    4*(2:ℤ)^(16+i) < denProduct i:=by
  induction k generalizing a with
  | zero=>omega
  | succ k ih=>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp h
    by_cases eq:i=a
    · subst i;exact of_decide_eq_true first
    · apply ih (a+1) _ (by omega) (by omega)
      change initialCheck k (2^(16+(a+1))) (next (registers a))=true
      rw [←Nat.add_assoc,pow_succ,mul_comm];exact rest
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem force_switch : OMA.R_oeis_a048820_R1_H3_R15_H1_R1.H2:=by
  intro n late weak
  change denProduct n ≤ 4*(2:ℤ)^(16+n) at weak
  have equiv (i:ℕ):strong i ↔ 4*(2:ℤ)^(16+i)<denProduct i:=by
    rw [←area_cast];unfold strong;exact_mod_cast Iff.rfl
  have small:¬strong n:=fun h=>(not_lt_of_ge weak) ((equiv n).mp h)
  have first (i:ℕ) (h:i<4096):strong i:=(equiv i).mpr (initial_sound 4096 0 (by decide +kernel) i (by omega) h)
  obtain ⟨j,after,⟨side,ratio,turn⟩,bad⟩:=weak_at_switch late small first
  refine ⟨j,after,?_,le_of_not_gt (fun better=>bad ((equiv j).mpr better))⟩
  rw [path_direction] at turn
  cases side
  · right
    refine ⟨ratio,?_⟩
    change midpoint (registers j) ≤ 0
    simpa using turn
  · left
    refine ⟨ratio,?_⟩
    change 0 < midpoint (registers j)
    simpa using turn

end MinkowskiSeparation.Bisection.Fourfold
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R15_H1_R1.H2:=MinkowskiSeparation.Bisection.Fourfold.force_switch
