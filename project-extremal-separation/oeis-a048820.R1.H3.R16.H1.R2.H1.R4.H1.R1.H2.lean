import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1
/-! Strict monotonicity and density of Farey graph vertices certify each link. Credit: @Oceanswave. -/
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
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem coarsest {a b : ℝ} (ha : 0<a) (hb : b<1) (ab : a<b) :
    ∃ m k : ℕ, k%2=1 ∧ (k:ℝ)-1≤2^m*a ∧ 2^m*a<k ∧ (k:ℝ)<2^m*b ∧ 2^m*b≤k+1 := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, (2:ℝ)^n*a<k ∧ (k:ℝ)<2^n*b
  have ex : ∃ n : ℕ,P n := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (2/(b-a)) (show (1:ℝ)<2 by norm_num)
    have span:=(div_lt_iff₀ (sub_pos.mpr ab)).mp h
    have nn : 0≤(2:ℝ)^n*a := by positivity
    refine ⟨n,⌊(2:ℝ)^n*a⌋₊+1,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2:ℝ)^n*a)
    · push_cast
      linarith [Nat.floor_le nn]
  have nonzero : Nat.find ex≠0 := by
    intro z
    obtain ⟨k,h₁,h₂⟩ := z ▸ Nat.find_spec ex
    simp only [pow_zero,one_mul] at h₁ h₂
    have lo : (0:ℝ)<k := lt_trans ha h₁
    have hi : (k:ℝ)<1 := lt_trans h₂ hb
    have lo' : 0<k := by exact_mod_cast lo
    have hi' : k<1 := by exact_mod_cast hi
    omega
  let u:=Nat.find ex-1
  have suc : u+1=Nat.find ex := by dsimp [u];omega
  have prev : ¬P u := Nat.find_min ex (by omega)
  obtain ⟨k,kl,kr⟩:=Nat.find_spec ex
  rw [←suc,pow_succ] at kl kr
  have odd : k%2=1 := by
    by_contra! h
    have same : 2*(k/2)=k := by omega
    have eq : (2:ℝ)*(k/2:ℕ)=k := by exact_mod_cast same
    apply prev
    exact ⟨k/2,by linarith,by linarith⟩
  have natEq : 2*(k/2)+1=k := by omega
  have eq : (2:ℝ)*(k/2:ℕ)+1=k := by exact_mod_cast natEq
  refine ⟨u+1,k,odd,?_,?_,?_,?_⟩ <;> rw [pow_succ]
  · by_contra! fail
    exact prev ⟨k/2,by linarith,by linarith⟩
  · exact kl
  · exact kr
  · by_contra! fail
    apply prev
    refine ⟨k/2+1,?_,?_⟩ <;> push_cast <;> linarith

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820
theorem unit_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1) (n:ℕ):
    (f^[n]) x∈Icc (0:ℝ) 1:=by
  induction n with
  | zero=>exact hx
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    have a:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by norm_num) ih ih.1
    have b:=Orbit.increasing hf ih (show (1:ℝ)∈Icc 0 1 by norm_num) ih.2
    rw [hf.2.1] at a;rw [hf.2.2.1] at b
    exact ⟨a,b⟩

theorem ordered_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (xy:x≤y) (n:ℕ):(f^[n]) x≤(f^[n]) y:=by
  induction n with
  | zero=>exact xy
  | succ n ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Orbit.increasing hf (unit_iterate hf hx _) (unit_iterate hf hy _) ih

theorem fixed_iterate {f:ℝ→ℝ} {x:ℝ} (fx:f x=x) (n:ℕ):(f^[n]) x=x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',ih,fx]

theorem mediant_floor {a b c d p q:ℕ} (det:b*c=a*d+1) (left:a*q<b*p) (right:p*d<c*q):b+d≤q:=by
  have L:=Nat.mul_le_mul_left d (show a*q+1≤b*p from left)
  have R:=Nat.mul_le_mul_left b (show p*d+1≤c*q from right)
  nlinarith only [L,R,congrArg (·*q) det]

end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth
open Set MinkowskiLocalSlopes.Mesh
private def vertexCode:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
private theorem vertexCode_eq (n i:ℕ):vertexCode n i=vertex n i:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    change (if i%2=0 then vertexCode n (i/2) else ((vertexCode n (i/2)).1+(vertexCode n (i/2+1)).1,(vertexCode n (i/2)).2+(vertexCode n (i/2+1)).2)) = _
    rw [vertex]
    split <;> simp only [ih,add]

def splitBand (n i:ℕ):Set ℝ:=
  Set.Icc (max (5/12) (max ((i:ℝ)/2^n) (point n i)))
    (min (3/7) (min (((i:ℝ)+1)/2^n) (point n (i+1))))

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem mono_strict {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):StrictMonoOn f (Icc (0:ℝ) 1):=by
  intro x hx y hy xy
  have weak:=Orbit.increasing hf hx hy xy.le
  apply lt_of_le_of_ne weak
  intro eq
  obtain ⟨q,xq,qy⟩:=exists_rat_btwn xy
  have hq:(q:ℝ)∈Icc (0:ℝ) 1:=⟨hx.1.trans xq.le,qy.le.trans hy.2⟩
  have sign:0≤q.num:=Rat.num_nonneg.mpr (by exact_mod_cast hq.1)
  have rep:(q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    rw [show (q.num.toNat:ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg sign,Rat.cast_def]
  have D:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
  have fits:q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (div_le_one D).mp (rep ▸ hq.2)
  have img:=Orbit.question_eq hf q.num.toNat q.den q.den_pos fits
  rw [←rep] at img
  have left:=Orbit.increasing hf hx hq xq.le
  have right:=Orbit.increasing hf hq hy qy.le
  have same:f x=f q:=le_antisymm left (right.trans_eq eq.symm)
  have p:=Orbit.dyadic_fiber hf hq _ _ img
  have w:=Orbit.dyadic_fiber hf hx _ _ (same.trans img)
  exact xq.ne (w.trans p.symm)

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

theorem dyadic_inside {a b:ℝ} (A:0≤a) (B:b≤1) (lt:a<b):
    ∃n j:ℕ,j≤2^n ∧ a<(j:ℝ)/2^n ∧ (j:ℝ)/2^n<b:=by
  obtain ⟨u,au,ub⟩:=exists_between lt
  obtain ⟨v,uv,vb⟩:=exists_between ub
  obtain ⟨n,j,_,_,lo,hi,_⟩:=Orbit.coarsest (A.trans_lt au) (vb.trans_le B) uv
  have M:0<(2:ℝ)^n:=by positivity
  have left:u<(j:ℝ)/2^n:=(lt_div_iff₀ M).mpr (by simpa only [mul_comm] using lo)
  have right:(j:ℝ)/2^n<v:=(div_lt_iff₀ M).mpr (by simpa only [mul_comm] using hi)
  have bound:j≤2^n:=by exact_mod_cast (div_le_one M).mp ((right.trans vb).le.trans B)
  exact ⟨n,j,bound,au.trans left,right.trans vb⟩

/-- Each step compares the preceding ordinate with the next Farey vertex.
The direction is true for a certificate bounding the orbit from above. -/
def before (up:Bool) (x y:ℝ):Prop:=if up then x<y else y<x
def chain (up:Bool):List (ℕ×ℕ)→ℝ→ℝ→Prop
  | [],x,y=>before up x y
  | (n,j)::rest,x,y=>j≤2^n ∧ before up x (point n j) ∧ chain up rest ((j:ℝ)/2^n) y

theorem one_link {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    before up (f x) y ↔ ∃n j:ℕ,j≤2^n ∧ before up x (point n j) ∧ before up ((j:ℝ)/2^n) y:=by
  have FX:=unit_iterate hf X 1
  change f x∈Icc (0:ℝ) 1 at FX
  have ord:=mono_strict hf
  cases up <;> simp only [before,Bool.false_eq_true,if_false,if_true]
  · constructor
    · intro h
      obtain ⟨n,j,fit,l,r⟩:=dyadic_inside Y.1 FX.2 h
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact ⟨n,j,fit,(ord.lt_iff_lt m X).mp (v.trans_lt r),l⟩
    · rintro ⟨n,j,fit,h,e⟩
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact e.trans (v ▸ ord m X h)
  · constructor
    · intro h
      obtain ⟨n,j,fit,l,r⟩:=dyadic_inside FX.1 Y.2 h
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact ⟨n,j,fit,(ord.lt_iff_lt X m).mp (l.trans_eq v.symm),r⟩
    · rintro ⟨n,j,fit,h,e⟩
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact (v ▸ ord X m h).trans e

theorem chain_append (up:Bool) (cs:List (ℕ×ℕ)) (n j:ℕ) (x y:ℝ):
    chain up (cs++[(n,j)]) x y ↔ chain up cs x (point n j) ∧ j≤2^n ∧ before up ((j:ℝ)/2^n) y:=by
  induction cs generalizing x with
  | nil=>simp only [List.nil_append,chain];tauto
  | cons a cs ih=>
    rcases a with ⟨m,i⟩
    simp only [List.cons_append,chain,ih]
    tauto

theorem orbit_chain_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ} (X:x∈Icc (0:ℝ) 1)
    (Y:y∈Icc (0:ℝ) 1) (up:Bool) (k:ℕ):
    before up ((f^[k]) x) y ↔ ∃cs:List (ℕ×ℕ),cs.length=k ∧ chain up cs x y:=by
  induction k generalizing y with
  | zero=>
    constructor
    · exact fun h=>⟨[],rfl,h⟩
    · rintro ⟨cs,sz,g⟩;rw [List.length_eq_zero_iff.mp sz] at g;exact g
  | succ k ih=>
    rw [Function.iterate_succ_apply',one_link hf (unit_iterate hf X k) Y up]
    constructor
    · rintro ⟨n,j,fit,left,right⟩
      obtain ⟨cs,sz,ok⟩:=(ih (mesh_value hf fit).1).mp left
      exact ⟨cs++[(n,j)],by simp [sz],(chain_append ..).mpr ⟨ok,fit,right⟩⟩
    · rintro ⟨cs,sz,ok⟩
      rcases List.eq_nil_or_concat cs with nil|⟨rs,⟨n,j⟩,eq⟩
      · simp [nil] at sz
      · subst cs
        obtain ⟨prev,fit,right⟩:=(chain_append up rs n j x y).mp (by simpa only [List.concat_eq_append] using ok)
        have len:rs.length=k:=by simpa using sz
        exact ⟨n,j,fit,(ih (mesh_value hf fit).1).mpr ⟨rs,len,prev⟩,right⟩
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def beforeQ (up:Bool) (p q a b:ℕ):Bool:=if up then decide (p*b<a*q) else decide (a*q<p*b)
def checkChain (up:Bool) (a b:ℕ):List (ℕ×ℕ)→ℕ→ℕ→Bool
  | [],p,q=>beforeQ up p q a b
  | (n,j)::rs,p,q=> decide (j≤2^n) && beforeQ up p q (vertex n j).1 (vertex n j).2 &&
    checkChain up a b rs j (2^n)

theorem beforeQ_correct (up:Bool) {p q a b:ℕ} (Q:0<q) (B:0<b):
    beforeQ up p q a b=true ↔ before up ((p:ℝ)/q) ((a:ℝ)/b):=by
  have qp:0<(q:ℝ):=by exact_mod_cast Q
  have bp:0<(b:ℝ):=by exact_mod_cast B
  cases up <;> simp only [beforeQ,before,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq]
  · rw [div_lt_div_iff₀ bp qp];exact_mod_cast Iff.rfl
  · rw [div_lt_div_iff₀ qp bp];exact_mod_cast Iff.rfl

theorem checkChain_correct (up:Bool) (rs:List (ℕ×ℕ)) {p q a b:ℕ} (Q:0<q) (B:0<b):
    checkChain up a b rs p q=true ↔ chain up rs ((p:ℝ)/q) ((a:ℝ)/b):=by
  induction rs generalizing p q with
  | nil=>exact beforeQ_correct up Q B
  | cons z rs ih=>
    rcases z with ⟨n,j⟩
    simp only [checkChain,chain,Bool.and_eq_true,decide_eq_true_eq,beforeQ_correct up Q (positive n j),
      ih (Nat.two_pow_pos n),Nat.cast_pow,Nat.cast_ofNat,point,and_assoc]

theorem integer_orbit_comparison {p q a b:ℕ} (Q:0<q) (B:0<b) (P:p≤q) (A:a≤b)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (up:Bool) (k:ℕ):
    before up ((f^[k]) ((p:ℝ)/q)) ((a:ℝ)/b) ↔
    ∃rs:List (ℕ×ℕ),rs.length=k ∧ checkChain up a b rs p q=true:=by
  have qpos:0<(q:ℝ):=by exact_mod_cast Q
  have bpos:0<(b:ℝ):=by exact_mod_cast B
  have X:(p:ℝ)/q∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) qpos.le,(div_le_one qpos).mpr (by exact_mod_cast P)⟩
  have Y:(a:ℝ)/b∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) bpos.le,(div_le_one bpos).mpr (by exact_mod_cast A)⟩
  rw [orbit_chain_iff hf X Y]
  simp only [checkChain_correct up _ Q B]
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords

def lowerQ (s:Box):ℚ:=max (5/12) (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b))
def upperQ (s:Box):ℚ:=min (3/7) (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d))
def codeQ (v:ℚ):ℕ×ℕ:=(v.num.toNat,v.den)
def failedChain (s:Box) (rs:List (ℕ×ℕ)):Bool:=
  let l:=codeQ (lowerQ s);let r:=codeQ (upperQ s);let p:=2*s.j+1;let q:=2*s.m
  checkChain true l.1 l.2 rs p q || checkChain false r.1 r.2 rs p q ||
    checkChain false p q rs l.1 l.2 || checkChain true p q rs r.1 r.2

theorem band_endpoints (n i:ℕ):splitBand n i=Icc ((lowerQ (mesh n i):ℚ):ℝ) ((upperQ (mesh n i):ℚ):ℝ):=by
  unfold splitBand lowerQ upperQ
  push_cast
  simp only [mesh,point,Nat.cast_pow,Nat.cast_ofNat]

private theorem code_value (v:ℚ) (V:v∈Icc (0:ℚ) 1):
    0<(codeQ v).2 ∧ (codeQ v).1≤(codeQ v).2 ∧ (((codeQ v).1:ℝ)/(codeQ v).2)=(v:ℝ):=by
  have e:(v.num.toNat:ℝ)=(v.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr V.1)
  have eq:((v.num.toNat:ℝ)/v.den)=(v:ℝ):=by rw [e,Rat.cast_def]
  refine ⟨v.den_pos,?_,eq⟩
  have top:(v:ℝ)≤1:=by exact_mod_cast V.2
  rw [←eq] at top
  exact_mod_cast (div_le_one (by exact_mod_cast v.den_pos : 0<(v.den:ℝ))).mp top

private theorem unit_bounds {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    lowerQ (mesh n i)∈Icc (0:ℚ) 1 ∧ upperQ (mesh n i)∈Icc (0:ℚ) 1:=by
  let s:=mesh n i
  have P:0<(s.m:ℚ):=by change 0<((2^n:ℕ):ℚ);positivity
  have realBound:((s.a:ℝ)/s.b)≤1:=(mesh_value hf fit.le).1.2
  have lb:((s.a:ℚ)/s.b)≤1:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact realBound
  have j:((s.j:ℚ)/s.m)≤1:=(div_le_one P).mpr (by exact_mod_cast fit.le)
  change max (5/12:ℚ) (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b))∈Icc 0 1 ∧
    min (3/7:ℚ) (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d))∈Icc 0 1
  exact ⟨⟨(by norm_num : (0:ℚ)≤5/12).trans (le_max_left ..),max_le (by norm_num) (max_le j lb)⟩,
    ⟨le_min (by norm_num) (le_min (by positivity) (by positivity)),(min_le_left ..).trans (by norm_num : (3/7:ℚ)≤1)⟩⟩

theorem integer_split_escape {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    (∃k:ℕ,¬((f^[k]) z∈splitBand n i ∧ z∈(f^[k]) '' splitBand n i)) ↔
    ∃rs:List (ℕ×ℕ),failedChain (mesh n i) rs=true:=by
  let s:=mesh n i
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  let l:ℝ:=lowerQ s;let r:ℝ:=upperQ s
  have P:2*s.j+1≤2*s.m:=by change 2*i+1≤2*2^n;omega
  have Q:0<2*s.m:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have val:((2*s.j+1:ℕ):ℝ)/(2*s.m:ℕ)=z:=by dsimp [s,z,mesh];push_cast;rw [pow_succ,mul_comm (2:ℝ) (2^n)]
  obtain ⟨ll,rr⟩:=unit_bounds fit hf
  obtain ⟨lp,lf,lv⟩:=code_value (lowerQ s) ll
  obtain ⟨rp,rf,rv⟩:=code_value (upperQ s) rr
  have LM:l∈Icc (0:ℝ) 1:=⟨by dsimp only [l];exact_mod_cast ll.1,by dsimp only [l];exact_mod_cast ll.2⟩
  have RM:r∈Icc (0:ℝ) 1:=⟨by dsimp only [r];exact_mod_cast rr.1,by dsimp only [r];exact_mod_cast rr.2⟩
  have band:splitBand n i=Icc l r:=band_endpoints n i
  have cert (k:ℕ):
      ((f^[k]) z<l ∨ r<(f^[k]) z ∨ z<(f^[k]) l ∨ (f^[k]) r<z) ↔
      ∃rs:List (ℕ×ℕ),rs.length=k ∧ failedChain s rs=true:=by
    have A:=integer_orbit_comparison Q lp P lf hf true k
    have B:=integer_orbit_comparison Q rp P rf hf false k
    have C:=integer_orbit_comparison lp Q lf P hf false k
    have D:=integer_orbit_comparison rp Q rf P hf true k
    rw [val,lv] at A C;rw [val,rv] at B D
    simp only [before,Bool.false_eq_true,if_false,if_true] at A B C D
    change _ ↔ ∃rs:List (ℕ×ℕ),rs.length=k ∧ failedChain s rs=true
    rw [show l=((lowerQ s:ℚ):ℝ) from rfl,show r=((upperQ s:ℚ):ℝ) from rfl,A,B,C,D]
    simp only [failedChain,Bool.or_eq_true]
    grind
  have maps:MapsTo f (Icc (0:ℝ) 1) (Icc 0 1):=fun _ h=>unit_iterate hf h 1
  change (∃k:ℕ,¬((f^[k]) z∈_ ∧ z∈(f^[k]) '' _)) ↔ _
  rw [band]
  constructor
  · rintro ⟨k,out⟩
    by_cases lr:l≤r
    · have cov:=intermediate_value_Icc lr ((hf.1.iterate maps k).mono (show Icc l r⊆Icc (0:ℝ) 1 from fun t h=>⟨LM.1.trans h.1,h.2.trans RM.2⟩))
      have h:(f^[k]) z<l ∨ r<(f^[k]) z ∨ z<(f^[k]) l ∨ (f^[k]) r<z:=by
        by_contra! no;exact out ⟨⟨no.1,no.2.1⟩,cov ⟨no.2.2.1,no.2.2.2⟩⟩
      obtain ⟨rs,_,ok⟩:=(cert k).mp h;exact ⟨rs,ok⟩
    · have h:z<l ∨ r<z:=by grind
      obtain ⟨rs,_,ok⟩:=(cert 0).mp (by simpa using (h.imp_right (fun a=>Or.inl a) : z<l ∨ r<z ∨ z<l ∨ r<z))
      exact ⟨rs,ok⟩
  · rintro ⟨rs,ok⟩
    refine ⟨rs.length,?_⟩
    rintro ⟨h,⟨t,ht,eq⟩⟩
    have T:t∈Icc (0:ℝ) 1:=⟨LM.1.trans ht.1,ht.2.trans RM.2⟩
    have lo:=ordered_iterate hf LM T ht.1 rs.length
    have hi:=ordered_iterate hf T RM ht.2 rs.length
    rw [eq] at lo hi
    rcases (cert rs.length).mpr ⟨rs,rfl,ok⟩ with a|b|c|d
    · exact a.not_ge h.1
    · exact b.not_ge h.2
    · exact c.not_ge lo
    · exact d.not_ge hi
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open MinkowskiLocalSlopes.Mesh MixedGrowth
private def foldCode (V:ℕ→ℕ→ℕ×ℕ):=let test:=fun (up:Bool) (p q a b:ℕ)=>if up then decide (p*b<a*q) else decide (a*q<p*b); fun (up:Bool) (a b:ℕ) (rs:List (ℕ×ℕ))=>rs.foldr (fun g tail (p q:ℕ)=>decide (g.2≤2^g.1) && test up p q (V g.1 g.2).1 (V g.1 g.2).2 && tail g.2 (2^g.1)) (fun p q=>test up p q a b)
private def failCode (V:ℕ→ℕ→ℕ×ℕ):=let run:=foldCode V; fun (n i:ℕ) (rs:List (ℕ×ℕ))=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let h:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    run true l.num.toNat l.den rs p q || run false h.num.toNat h.den rs p q || run false p q rs l.num.toNat l.den || run true p q rs h.num.toNat h.den

private theorem fold_eq (up:Bool) (a b:ℕ) (rs:List (ℕ×ℕ)):
    ∀p q,foldCode vertex up a b rs p q=checkChain up a b rs p q:=by
  induction rs with
  | nil=>intro p q;rfl
  | cons g rs ih=>
    rcases g with ⟨n,j⟩
    intro p q
    change (_ && foldCode vertex up a b rs j (2^n))=(_ && checkChain up a b rs j (2^n))
    rw [ih];rfl
private theorem fail_eq (n i:ℕ) (rs:List (ℕ×ℕ)):
    failCode vertex n i rs=failedChain (mesh n i) rs:=by
  unfold failCode failedChain
  dsimp only
  simp only [fold_eq]
  rfl
end MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiSeparation MinkowskiSeparation.MixedGrowth MinkowskiSeparation.LevelTest MinkowskiLocalSlopes.Mesh
theorem OMA.solution:OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1.H2:=by
  intro f hf n i fit h
  obtain ⟨rs,valid⟩:=h
  change failCode vertexCode n i rs=true at valid
  rw [show vertexCode=vertex from funext (fun n=>funext (vertexCode_eq n)),fail_eq] at valid
  have escape:=(integer_split_escape fit hf).mpr ⟨rs,valid⟩
  obtain ⟨k,out⟩:=escape
  use k
  let bnd:Set ℝ:=Icc (max (5/12:ℝ) (max ((i:ℝ)/2^n) (((vertexCode n i).1:ℝ)/(vertexCode n i).2)))
    (min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (((vertexCode n (i+1)).1:ℝ)/(vertexCode n (i+1)).2)))
  have ee:bnd=splitBand n i:=by dsimp only [bnd];rw [vertexCode_eq,vertexCode_eq];rfl
  change ¬((f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈bnd ∧ (((2*i+1:ℕ):ℝ)/2^(n+1))∈(f^[k]) '' bnd)
  rwa [ee]
