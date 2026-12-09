import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
/-! Exact first empty cells on both sides of a displaced dyadic vertex give a closed fixed-free interval. Credit: @Oceanswave. -/
/-! A failed split is equivalent to a matching intersection between closed Farey and dyadic cells on each half. Reduce search to the closed cells touching the test segment. Credit: @Oceanswave. -/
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
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
theorem point_order {n a b:ℕ} (ab:a≤b) (fit:b≤2^n):point n a≤point n b:=MinkowskiLocalSlopes.Mesh.Orbit.ordered n ab fit
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem vertex_lift (n j d:ℕ):vertex (n+d) (2^d*j)=vertex n j:=by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,show 2^(d+1)*j=2*(2^d*j) by ring,even_vertex,ih]

theorem ordinate_lift (n j d:ℕ):(((2^d*j:ℕ):ℝ)/2^(n+d))=(j:ℝ)/2^n:=by
  push_cast
  rw [pow_add]
  field_simp

def tower (cs:List (ℕ×ℕ)):ℕ:=cs.foldr (fun g h=>max g.1 h) 0
def liftTo (h:ℕ) (g:ℕ×ℕ):ℕ×ℕ:=(h,2^(h-g.1)*g.2)

theorem lift_chain (up:Bool) (cs:List (ℕ×ℕ)) (h:ℕ) (depth:tower cs≤h) (x y:ℝ):
    chain up (cs.map (liftTo h)) x y ↔ chain up cs x y:=by
  induction cs generalizing x with
  | nil=>rfl
  | cons g cs ih=>
    rcases g with ⟨n,j⟩
    change max n (tower cs)≤h at depth
    obtain ⟨nd,cd⟩:=max_le_iff.mp depth
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le nd
    have node:point (n+d) (2^d*j)=point n j:=by unfold point;rw [vertex_lift]
    have bounds:2^d*j≤2^(n+d) ↔ j≤2^n:=by
      rw [pow_add,mul_comm (2^n)]
      exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos d)
    simp only [List.map_cons,liftTo,Nat.add_sub_cancel_left,chain,bounds,node,ordinate_lift,ih cd]

def rowList (h:ℕ) (cs:List ℕ):List (ℕ×ℕ):=cs.map (fun j=>(h,j))

theorem one_row_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool) (k:ℕ):
    before up ((f^[k]) x) y ↔ ∃h:ℕ,∃js:List ℕ,js.length=k ∧ chain up (rowList h js) x y:=by
  rw [orbit_chain_iff hf X Y]
  constructor
  · rintro ⟨cs,l,c⟩
    let h:=tower cs
    refine ⟨h,cs.map (fun g=>(liftTo h g).2),by simpa using l,?_⟩
    have valid:=(lift_chain up cs h (by rfl) x y).mpr c
    simp only [rowList,List.map_map,Function.comp_def]
    exact valid
  · rintro ⟨h,js,l,c⟩
    exact ⟨rowList h js,by simpa [rowList] using l,c⟩
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.ChainCover
open Set
variable {α β:Type*} [DecidableEq α] [LinearOrder β]

def walk (vertex height:α→β):List α→β→β→Prop
  | [],x,y=>x<y
  | a::cs,x,y=>x<vertex a ∧ walk vertex height cs (height a) y

omit [DecidableEq α] in
theorem walk_covers {v h:α→β} {cs:List α} {x y:β} (valid:walk v h cs x y)
    (t:β) (mem:t∈Icc y x):∃a∈cs,h a<t ∧ t<v a:=by
  induction cs generalizing x with
  | nil=>exact (not_lt_of_ge (mem.1.trans mem.2) valid).elim
  | cons a cs ih=>
    by_cases small:h a<t
    · exact ⟨a,List.mem_cons_self,small,mem.2.trans_lt valid.1⟩
    · obtain ⟨b,in_,pair⟩:=ih valid.2 ⟨mem.1,le_of_not_gt small⟩
      exact ⟨b,List.mem_cons_of_mem a in_,pair⟩

theorem cover_walk (v h:α→β) (S:Finset α) (x y:β)
    (cover:∀t∈Icc y x,∃a∈S,h a<t ∧ t<v a):
    ∃cs:List α,cs.Nodup ∧ cs.length≤S.card ∧ (∀a∈cs,a∈S) ∧ walk v h cs x y:=by
  by_cases done:x<y
  · exact ⟨[],by simp,by simp,by simp,done⟩
  obtain ⟨a,ha,down,above⟩:=cover x ⟨le_of_not_gt done,le_rfl⟩
  have short:∀t∈Icc y (h a),∃b∈S.erase a,h b<t ∧ t<v b:=by
    intro t ht
    obtain ⟨b,hb,lo,hi⟩:=cover t ⟨ht.1,ht.2.trans down.le⟩
    have ne:b≠a:=by rintro rfl;exact lo.not_ge ht.2
    exact ⟨b,Finset.mem_erase.mpr ⟨ne,hb⟩,lo,hi⟩
  obtain ⟨cs,nd,sz,support,rest⟩:=cover_walk v h (S.erase a) (h a) y short
  have card: (S.erase a).card<S.card:=Finset.card_erase_lt_of_mem ha
  have fresh:a∉cs:=fun gg=>Finset.notMem_erase a S (support a gg)
  refine ⟨a::cs,List.nodup_cons.mpr ⟨fresh,nd⟩,by simpa using (show cs.length+1≤S.card by omega),?_,above,rest⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|inside
  · exact ha
  · exact Finset.mem_of_mem_erase (support b inside)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

theorem finite_cover_iff (v h:α→β) (S:Finset α) (x y:β):
    (∀t∈Icc y x,∃a∈S,h a<t ∧ t<v a) ↔
    ∃cs:List α,cs.Nodup ∧ cs.length≤S.card ∧ (∀a∈cs,a∈S) ∧ walk v h cs x y:=by
  refine ⟨cover_walk v h S x y,?_⟩
  rintro ⟨cs,_,_,support,ok⟩ t ht
  obtain ⟨a,mem,lo,hi⟩:=walk_covers ok t ht
  exact ⟨a,support a mem,lo,hi⟩
end MinkowskiSeparation.ChainCover
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh ChainCover

def coordinate (up:Bool) (x:ℝ):ℝ:=if up then x else -x
theorem before_coordinate (up:Bool) (x y:ℝ):before up x y ↔ coordinate up x<coordinate up y:=by
  cases up <;> simp [before,coordinate]
noncomputable def vin (up:Bool) (h j:ℕ):ℝ:=coordinate up (point h j)
noncomputable def vout (up:Bool) (h j:ℕ):ℝ:=coordinate up ((j:ℝ)/2^h)

theorem row_walk (up:Bool) (h:ℕ) (cs:List ℕ) (x y:ℝ):
    chain up (rowList h cs) x y ↔ (∀j∈cs,j≤2^h) ∧
      ChainCover.walk (vin up h) (vout up h) cs (coordinate up x) (coordinate up y):=by
  induction cs generalizing x with
  | nil=>simp [rowList,chain,ChainCover.walk,before_coordinate]
  | cons j cs ih=>
    change (j≤2^h ∧ before up x (point h j) ∧ chain up (rowList h cs) ((j:ℝ)/2^h) y) ↔ _
    rw [ih,before_coordinate]
    simp only [List.forall_mem_cons,ChainCover.walk,vin,vout]
    tauto

def rowCover (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  ∀t∈Icc (coordinate up y) (coordinate up x),∃j≤2^h,vout up h j<t ∧ t<vin up h j

theorem row_cover_iff (up:Bool) (h:ℕ) (x y:ℝ):rowCover up h x y ↔
    ∃cs:List ℕ,cs.Nodup ∧ cs.length≤2^h+1 ∧ chain up (rowList h cs) x y:=by
  let S:=Finset.range (2^h+1)
  have membership (j:ℕ):j∈S ↔ j≤2^h:=Finset.mem_range.trans Nat.lt_succ_iff
  have eqv:=finite_cover_iff (vin up h) (vout up h) S (coordinate up x) (coordinate up y)
  simpa only [rowCover,row_walk, membership, S, Finset.card_range,and_assoc] using eqv

theorem orbit_ever_iff_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,rowCover up h x y:=by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨h,cs,_,valid⟩:=(one_row_iff hf X Y up k).mp ok
    obtain ⟨fit,walk_⟩:=(row_walk ..).mp valid
    refine ⟨h,fun t ht=>?_⟩
    obtain ⟨j,mem,rest⟩:=walk_covers walk_ t ht
    exact ⟨j,fit j mem,rest⟩
  · rintro ⟨h,cover⟩
    obtain ⟨cs,_,_,ok⟩:=(row_cover_iff ..).mp cover
    exact ⟨cs.length,(one_row_iff hf X Y up cs.length).mpr ⟨h,cs,rfl,ok⟩⟩

theorem cover_events {α β:Type*} [DecidableEq α] [LinearOrder β]
    (S:Finset α) (v h:α→β) (a b:β):
    (∀t∈Icc a b,∃j∈S,h j<t ∧ t<v j) ↔
    ∀z∈insert b (S.image h),z∈Icc a b → ∃j∈S,h j<z ∧ z<v j:=by
  constructor
  · exact fun all_ z _ hz=>all_ z hz
  · intro all_ t ht
    let E:=(insert b (S.image h)).filter (fun z=>t≤z)
    have B:b∈E:=Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ht.2⟩
    let z:=E.min' ⟨b,B⟩
    have Z:z∈E:=Finset.min'_mem .. 
    obtain ⟨event,tz⟩:=Finset.mem_filter.mp Z
    have zb:z≤b:=Finset.min'_le _ _ B
    obtain ⟨j,hj,low,high⟩:=all_ z event ⟨ht.1.trans tz,zb⟩
    refine ⟨j,hj,?_,tz.trans_lt high⟩
    by_contra! bad
    have mem:h j∈E:=Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hj),bad⟩
    exact low.not_ge (Finset.min'_le _ _ mem)

def eventsPass (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  let S:=Finset.range (2^h+1)
  ∀t∈insert (coordinate up x) (S.image (vout up h)),
    t∈Icc (coordinate up y) (coordinate up x) → ∃j∈S,vout up h j<t ∧ t<vin up h j

theorem row_cover_events (up:Bool) (h:ℕ) (x y:ℝ):rowCover up h x y ↔ eventsPass up h x y:=by
  simpa only [rowCover, eventsPass,Finset.mem_range,Nat.lt_succ_iff] using
    cover_events (Finset.range (2^h+1)) (vin up h) (vout up h) (coordinate up y) (coordinate up x)

theorem orbit_ever_iff_events {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,eventsPass up h x y:=by
  rw [orbit_ever_iff_cover hf X Y up]
  simp only [row_cover_events]
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def crossing (up:Bool) (h:ℕ) (t:ℝ):Prop:=∃j≤2^h,vout up h j<t ∧ t<vin up h j

/-- At a dyadic ordinate, one adjacent vertex is extremal among all eligible vertices. -/
def neighbor (up:Bool) (h m:ℕ):Prop:=
  if up then (0 < m ∧ (m:ℝ)/2^h < point h (m-1))
  else (m < 2^h ∧ point h (m+1) < (m:ℝ)/2^h)

theorem crossing_dyadic (up:Bool) (h m:ℕ) (fit:m≤2^h):
    crossing up h (vout up h m) ↔ neighbor up h m:=by
  have P:0<(2:ℝ)^h:=by positivity
  cases up
  · simp only [crossing,neighbor,vin,vout,coordinate,Bool.false_eq_true,if_false,neg_lt_neg_iff,div_lt_div_iff_of_pos_right P,Nat.cast_lt]
    constructor
    · rintro ⟨j,in_,gt,low⟩
      exact ⟨gt.trans_le in_,(point_order (show m+1≤j by omega) in_).trans_lt low⟩
    · rintro ⟨lt,sign⟩
      exact ⟨m+1,by omega,by omega,sign⟩
  · simp only [crossing,neighbor,vin,vout,coordinate,if_true,div_lt_div_iff_of_pos_right P,Nat.cast_lt]
    constructor
    · rintro ⟨j,in_,lt,high⟩
      exact ⟨by omega,high.trans_le (point_order (show j ≤ m-1 by omega) (show m-1≤2^h by omega))⟩
    · rintro ⟨pos,sign⟩
      exact ⟨m-1,by omega,by omega,sign⟩

def localRowPass (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  coordinate up x<coordinate up y ∨
    crossing up h (coordinate up x) ∧
      ∀m≤2^h,vout up h m∈Icc (coordinate up y) (coordinate up x) → neighbor up h m

theorem events_local (up:Bool) (h:ℕ) (x y:ℝ):eventsPass up h x y ↔ localRowPass up h x y:=by
  let X:=coordinate up x;let Y:=coordinate up y;let S:=Finset.range (2^h+1)
  have memS (j:ℕ):j∈S ↔ j≤2^h:=Finset.mem_range.trans Nat.lt_succ_iff
  change (∀t∈insert X (S.image (vout up h)),t∈Icc Y X →
    ∃j∈S,vout up h j<t ∧ t<vin up h j) ↔ _
  simp only [memS]
  change (∀t∈insert X (S.image (vout up h)),t∈Icc Y X → crossing up h t) ↔ _
  constructor
  · intro all_
    by_cases done:X<Y
    · exact Or.inl done
    · refine Or.inr ⟨all_ X (Finset.mem_insert_self ..) ⟨le_of_not_gt done,le_rfl⟩,?_⟩
      intro m fit win
      exact (crossing_dyadic up h m fit).mp (all_ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((memS m).mpr fit))) win)
  · intro ok t event win
    rcases ok with done|⟨endpoint,others⟩
    · exact (done.not_ge (win.1.trans win.2)).elim
    rcases Finset.mem_insert.mp event with eq|inner
    · exact eq ▸ endpoint
    · obtain ⟨m,mem,rfl⟩:=Finset.mem_image.mp inner
      exact (crossing_dyadic up h m ((memS m).mp mem)).mpr (others m ((memS m).mp mem) win)

theorem orbit_ever_iff_local_row {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,localRowPass up h x y:=by
  rw [orbit_ever_iff_events hf X Y up]
  simp only [events_local]
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def coordQ (up:Bool) (x:ℚ):ℚ:=if up then x else -x
def pointQ (h j:ℕ):ℚ:=((vertex h j).1:ℚ)/(vertex h j).2
def inQ (up:Bool) (h j:ℕ):ℚ:=coordQ up (pointQ h j)
def outQ (up:Bool) (h j:ℕ):ℚ:=coordQ up ((j:ℚ)/2^h)
def neighborQ (up:Bool) (h j:ℕ):Bool:=
  decide ((if up then 0 < j else j < 2^h) ∧ outQ up h j < inQ up h (if up then j-1 else j+1))

def sweep (up:Bool) (h:ℕ) (x y:ℚ):Bool:=
  let X:=coordQ up x;let Y:=coordQ up y;let js:=List.range (2^h+1)
  decide (X<Y) || (js.any (fun j=>decide (outQ up h j<X ∧ X < inQ up h j)) &&
    js.all (fun j=> !(decide (Y≤outQ up h j ∧ outQ up h j≤X)) || neighborQ up h j))

private theorem coord_cast (up:Bool) (x:ℚ):((coordQ up x:ℚ):ℝ)=coordinate up (x:ℝ):=by
  cases up <;> simp [coordQ,coordinate]
private theorem pin_cast (up:Bool) (h j:ℕ):((inQ up h j:ℚ):ℝ)=vin up h j:=by
  rw [inQ,coord_cast,vin];congr 1
  simp [pointQ,point]
private theorem pout_cast (up:Bool) (h j:ℕ):((outQ up h j:ℚ):ℝ)=vout up h j:=by
  rw [outQ,coord_cast,vout];push_cast;rfl

theorem neighborQ_correct (up:Bool) (h j:ℕ):neighborQ up h j=true ↔ neighbor up h j:=by
  rw [neighborQ,decide_eq_true_eq]
  have eq (k:ℕ):(outQ up h j < inQ up h k) ↔ vout up h j<vin up h k:=by
    rw [←pout_cast,←pin_cast,Rat.cast_lt]
  rw [eq]
  cases up <;> simp [neighbor,vout,vin,coordinate]

theorem sweep_correct (up:Bool) (h:ℕ) (x y:ℚ):
    sweep up h x y=true ↔ localRowPass up h (x:ℝ) (y:ℝ):=by
  simp only [sweep,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,neighborQ_correct,
    localRowPass,crossing,←coord_cast,←pout_cast,←pin_cast,mem_Icc,Rat.cast_lt,Rat.cast_le]
  simp only [←imp_iff_not_or]

theorem orbit_ever_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℚ}
    (X:(x:ℝ)∈Icc (0:ℝ) 1) (Y:(y:ℝ)∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) (x:ℝ)) (y:ℝ)) ↔ ∃h,sweep up h x y=true:=by
  rw [orbit_ever_iff_local_row hf X Y up]
  simp only [sweep_correct]
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

private theorem pointQ_le {h j k:ℕ} (le:j≤k) (fit:k≤2^h):pointQ h j≤pointQ h k:=by
  have hreal:=point_order le fit
  unfold pointQ
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact hreal

def edgeTest (up:Bool) (h:ℕ) (x:ℚ):Bool:=
  let d:=x*2^h
  if up then decide (0<x ∧ x<pointQ h (⌈d⌉₊-1))
  else decide ((⌊d⌋₊+1)≤2^h ∧ pointQ h (⌊d⌋₊+1)<x)

theorem edge_correct (up:Bool) (h:ℕ) (x:ℚ) (hx:x∈Icc (0:ℚ) 1):
    edgeTest up h x=true ↔ ∃j:ℕ,j≤2^h ∧ outQ up h j<coordQ up x ∧ coordQ up x < inQ up h j:=by
  let M:ℚ:=2^h
  let d:=x*M
  have P:0<M:=by dsimp [M];positivity
  have D:0≤d:=mul_nonneg hx.1 P.le
  have top:d≤((2^h:ℕ):ℚ):=by push_cast; exact (mul_le_of_le_one_left P.le hx.2)
  have L:⌈d⌉₊≤2^h:=Nat.ceil_le.mpr top
  have right (j:ℕ):x<(j:ℚ)/M ↔ ⌊d⌋₊<j:=(lt_div_iff₀ P).trans (Nat.floor_lt D).symm
  have left (j:ℕ):(j:ℚ)/M<x ↔ j < ⌈d⌉₊:=(div_lt_iff₀ P).trans Nat.lt_ceil.symm
  cases up
  · simp only [edgeTest,outQ,inQ,coordQ,Bool.false_eq_true,if_false,decide_eq_true_eq,neg_lt_neg_iff]
    change (⌊d⌋₊+1≤2^h ∧ pointQ h (⌊d⌋₊+1)<x) ↔ ∃j:ℕ,j≤2^h ∧ x<(j:ℚ)/M ∧ pointQ h j<x
    simp only [right]
    constructor
    · rintro ⟨fit,sign⟩;exact ⟨_,fit,by omega,sign⟩
    · rintro ⟨j,fit,gt,sign⟩
      exact ⟨by omega,(pointQ_le (show ⌊d⌋₊+1≤j by omega) fit).trans_lt sign⟩
  · simp only [edgeTest,outQ,inQ,coordQ,if_true,decide_eq_true_eq]
    change (0<x ∧ x<pointQ h (⌈d⌉₊-1)) ↔ ∃j:ℕ,j≤2^h ∧ (j:ℚ)/M<x ∧ x<pointQ h j
    simp only [left]
    constructor
    · rintro ⟨xp,sg⟩
      have c:0<⌈d⌉₊:=Nat.ceil_pos.mpr (mul_pos xp P)
      exact ⟨_,by omega,by omega,sg⟩
    · rintro ⟨j,jfit,jl,sg⟩
      have dp:0<d:=Nat.ceil_pos.mp (by omega)
      exact ⟨(mul_pos_iff_of_pos_right P).mp dp,sg.trans_le (pointQ_le (show j ≤ ⌈d⌉₊-1 by omega) (by omega))⟩

def indices (h:ℕ) (a b:ℚ):List ℕ:=
  let l:=⌈a*2^h⌉₊;let u:=⌊b*2^h⌋₊;List.range' l (u+1-l)

theorem mem_indices {h m:ℕ} {a b:ℚ} (bp:0≤b) (bu:b≤1):
    m∈indices h a b ↔ m≤2^h ∧ a≤(m:ℚ)/2^h ∧ (m:ℚ)/2^h≤b:=by
  have P:0<(2:ℚ)^h:=by positivity
  have D:0≤b*2^h:=mul_nonneg bp P.le
  have U:⌊b*2^h⌋₊≤2^h:=Nat.floor_le_of_le (by push_cast;exact mul_le_of_le_one_left P.le bu)
  rw [indices,List.mem_range'_1,le_div_iff₀ P,div_le_iff₀ P,←Nat.ceil_le,←Nat.le_floor_iff D]
  omega

def fastSweep (up:Bool) (h:ℕ) (x y:ℚ):Bool:=
  let a:=if up then y else x;let b:=if up then x else y
  decide (b<a) || (edgeTest up h x && (indices h a b).all (neighborQ up h))

theorem fast_sweep_eq (up:Bool) (h:ℕ) (x y:ℚ) (X:x∈Icc (0:ℚ) 1) (Y:y∈Icc (0:ℚ) 1):
    fastSweep up h x y=sweep up h x y:=by
  apply Bool.eq_iff_iff.mpr
  simp only [fastSweep,sweep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.not_eq_true',decide_eq_false_iff_not,←imp_iff_not_or,edge_correct up h x X]
  cases up <;> simp only [Bool.false_eq_true,if_false,if_true,coordQ,outQ,neg_le_neg_iff,neg_lt_neg_iff,
    mem_indices X.1 X.2,mem_indices Y.1 Y.2]
  all_goals grind
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh
def scanCode (V:ℕ→ℕ→ℕ×ℕ):=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test))

theorem scan_code_eq (up:Bool) (h p q a b:ℕ):
    scanCode vertex up h p q a b = (decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) &&
      fastSweep up h ((p:ℚ)/q) ((a:ℚ)/b)):=by
  have eta (u:Bool):neighborQ u h=fun j=>decide ((if u then 0 < j else j < 2^h) ∧ outQ u h j < inQ u h (if u then j-1 else j+1)):=rfl
  cases up <;> simp only [scanCode,fastSweep,edgeTest,indices,eta,outQ,inQ,coordQ,pointQ,
    Bool.false_eq_true,if_false,if_true,Nat.cast_pow,Nat.cast_ofNat,neg_lt_neg_iff]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
    <;> norm_cast <;> simp

theorem scan_code_chain (up:Bool) (h p q a b:ℕ) (valid:scanCode vertex up h p q a b=true):
    ∃cs:List (ℕ×ℕ),checkChain up a b cs p q=true:=by
  rw [scan_code_eq] at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨Q,B,F,G⟩,pass⟩:=valid
  have unit (u v:ℕ) (hp:0<v) (fit:u≤v):(u:ℚ)/v∈Icc (0:ℚ) 1:=
    ⟨by positivity,(div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast fit)⟩
  rw [fast_sweep_eq _ _ _ _ (unit p q Q F) (unit a b B G)] at pass
  have local_:=(sweep_correct ..).mp pass
  have cov:=(row_cover_events ..).mpr ((events_local ..).mpr local_)
  obtain ⟨js,_,_,cs⟩:=(row_cover_iff ..).mp cov
  push_cast at cs
  exact ⟨rowList h js,(checkChain_correct up _ Q B).mpr cs⟩
end MinkowskiSeparation.LevelTest
namespace MinkowskiConstruction
open Set
open scoped unitInterval NNReal
noncomputable section

abbrev J := Set.Icc (0:ℝ) 1
abbrev E := C(J,ℝ)
def endpoints : Set E := {f | f 0=0 ∧ f 1=1}
abbrev F := ↥endpoints

private theorem closed_both : IsClosed endpoints :=
  (isClosed_eq (show Continuous (fun f:E => f 0) by fun_prop) continuous_const).inter
  (isClosed_eq (show Continuous (fun f:E => f 1) by fun_prop) continuous_const)

noncomputable instance : CompleteSpace F := closed_both.completeSpace_coe
instance : Nonempty F := ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩⟩

def flip (x:J) : J := ⟨1-x,by constructor <;> linarith [x.property.1,x.property.2]⟩

def fold (x:J) : J := Set.projIcc 0 1 zero_le_one ((x:ℝ)/max (1-(x:ℝ)) x)

private theorem denominator (x:J) : 0 < max (1-(x:ℝ)) x := by
  have := le_max_left (1-(x:ℝ)) x
  have := le_max_right (1-(x:ℝ)) x
  linarith

private theorem fold_val (x:J) : (fold x:ℝ)=(x:ℝ)/max (1-(x:ℝ)) x := by
  apply congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show (x:ℝ)/max (1-(x:ℝ)) x∈Set.Icc 0 1 from
    ⟨div_nonneg x.property.1 (denominator x).le,(div_le_one (denominator x)).mpr (le_max_right _ _)⟩))

private theorem fold_cont : Continuous fold := by
  apply continuous_projIcc.comp
  exact continuous_subtype_val.div ((continuous_const.sub continuous_subtype_val).max continuous_subtype_val)
    (fun x => (denominator x).ne')

private theorem flip_cont : Continuous flip := (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem fold_mid {x:J} (h:(x:ℝ)=1-x) : fold x = 1 := by
  apply Subtype.ext
  rw [fold_val,max_eq_right h.ge]
  change (x:ℝ)/x=1
  exact div_self (by linarith)

private theorem flip_mid {x:J} (h:(x:ℝ)=1-x) : flip x=x := Subtype.ext h.symm

def raw (f:F) (x:J) : ℝ :=
  if (x:ℝ)≤1-x then f.val (fold x)/2 else 1-f.val (fold (flip x))/2

private theorem raw_cont (f:F) : Continuous (raw f) := by
  apply Continuous.if_le _ _ continuous_subtype_val (continuous_const.sub continuous_subtype_val)
  · intro x h
    rw [flip_mid h,fold_mid h,f.property.2]
    norm_num
  · exact (f.val.continuous.comp fold_cont).div_const _
  · exact continuous_const.sub ((f.val.continuous.comp (fold_cont.comp flip_cont)).div_const _)

private theorem fold_zero : fold 0=0 := by
  apply Subtype.ext
  rw [fold_val]
  norm_num
private theorem flip_one : flip 1=0 := by apply Subtype.ext; norm_num [flip]

def transfer (f:F) : F := ⟨⟨raw f,raw_cont f⟩,by
  constructor
  · change raw f 0=0
    norm_num [raw,fold_zero,f.property.1]
  · change raw f 1=1
    norm_num [raw,flip_one,fold_zero,f.property.1]⟩

private theorem shrink : ContractingWith (1/2:ℝ≥0) transfer := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist (transfer f).val (transfer g).val ≤ _ * dist f.val g.val
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  change dist (raw f x) (raw g x) ≤ _ * dist f.val g.val
  rw [raw,raw]
  split
  · have h:=ContinuousMap.dist_apply_le_dist (f:=f.val) (g:=g.val) (fold x)
    rw [Real.dist_eq] at h ⊢
    rw [←sub_div,abs_div]
    norm_num at *
    linarith
  · have h:=ContinuousMap.dist_apply_le_dist (f:=g.val) (g:=f.val) (fold (flip x))
    rw [dist_comm g.val f.val,Real.dist_eq] at h
    rw [Real.dist_eq,show 1-f.val (fold (flip x))/2-(1-g.val (fold (flip x))/2)=(g.val (fold (flip x))-f.val (fold (flip x)))/2 by ring,abs_div]
    norm_num at *
    linarith

def solution : F := shrink.fixedPoint transfer
theorem solution_eq (x:J) : solution.val x = raw solution x := by
  exact (congrArg (fun h:F => h.val x) shrink.fixedPoint_isFixedPt.eq).symm
end
end MinkowskiConstruction


namespace MinkowskiConstruction
open Set OMA.S_oeis_a048820
noncomputable section

private theorem left_value (x:J) (h:(x:ℝ)≤1-x) :
    solution.val x = solution.val (fold x)/2 := by
  rw [solution_eq x,raw,if_pos h]

private theorem right_value (x:J) (h:1-(x:ℝ)≤x) :
    solution.val x = 1-solution.val (fold (flip x))/2 := by
  rcases eq_or_lt_of_le h with eq|lt
  · rw [left_value x eq.ge,MinkowskiConstruction.flip_mid eq.symm,MinkowskiConstruction.fold_mid eq.symm,solution.property.2]
    norm_num
  · rw [solution_eq x,raw,if_neg (not_le.mpr lt)]

private theorem reflection (x:J) : solution.val (flip x)=1-solution.val x := by
  have invol : flip (flip x)=x:=by apply Subtype.ext;change 1-(1-(x:ℝ))=x;ring
  by_cases h : (x:ℝ)≤1-x
  · have j : 1-((flip x):ℝ)≤flip x:=by change 1-(1-(x:ℝ))≤1-x;linarith
    rw [right_value _ j,invol,left_value x h]
  · have j : ((flip x):ℝ)≤1-(flip x:ℝ):=by change 1-(x:ℝ)≤1-(1-x);linarith
    rw [left_value _ j,right_value x (not_le.mp h).le]
    ring

private theorem image_mem (x:J) : (x:ℝ)/(1+x)∈Icc (0:ℝ) 1 := by
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  exact ⟨div_nonneg x.property.1 den.le,(div_le_one den).mpr (by linarith)⟩

private theorem transform (x:J) : solution.val ⟨(x:ℝ)/(1+x),image_mem x⟩ = solution.val x/2 := by
  let y:J:=⟨(x:ℝ)/(1+x),image_mem x⟩
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  have low : (y:ℝ)≤1-y:=by
    change (x:ℝ)/(1+x)≤1-x/(1+x)
    have t : (x:ℝ)/(1+x)≤1/2:= (div_le_iff₀ den).mpr (by linarith [x.property.2])
    linarith
  have back : fold y=x:=by
    apply Subtype.ext
    rw [MinkowskiConstruction.fold_val,max_eq_left low]
    change (x:ℝ)/(1+x)/(1-x/(1+x))=x
    have nz : 1-(x:ℝ)/(1+x)≠0:=by
      have t:=(image_mem x).1
      change (x:ℝ)/(1+x)≤1-x/(1+x) at low
      linarith
    field_simp
    <;> ring
  change solution.val y=solution.val x/2
  rw [left_value y low,back]

def minkowski (x:ℝ) : ℝ := solution.val (projIcc (0:ℝ) 1 zero_le_one x)
private theorem evaluate {x:ℝ} (h:x∈Icc (0:ℝ) 1) : minkowski x=solution.val ⟨x,h⟩ := by
  rw [minkowski,projIcc_of_mem zero_le_one h]

theorem exists_question : IsMinkowskiQuestionMark minkowski := by
  refine ⟨(solution.val.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · exact (evaluate (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.1
  · exact (evaluate (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.2
  · intro x hx
    have hm : 1-x∈Icc (0:ℝ) 1:=(flip ⟨x,hx⟩).property
    rw [evaluate hm,evaluate hx]
    exact reflection ⟨x,hx⟩
  · intro x hx
    rw [evaluate (image_mem ⟨x,hx⟩),evaluate hx]
    exact transform ⟨x,hx⟩
end
end MinkowskiConstruction
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords
theorem fast_iff_cover {x y:ℚ} (X:x∈Icc (0:ℚ) 1) (Y:y∈Icc (0:ℚ) 1) (up:Bool) (h:ℕ):
    fastSweep up h x y=true ↔ rowCover up h x y:=by
  rw [fast_sweep_eq up h x y X Y,sweep_correct,←events_local,←row_cover_events]

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def meshInterval (h j:ℕ):Set ℝ:=Icc ((j:ℝ)/2^h) (((j:ℝ)+1)/2^h)
def sameMeshCell (h:ℕ) (x y:ℝ):Prop:=∃j:ℕ,j<2^h ∧ x∈meshInterval h j ∧ y∈meshInterval h j
def fineOverlap (h j:ℕ):Set ℝ:=meshInterval h j ∩ Icc (point h j) (point h (j+1))

private theorem ordered_mesh_cell (h:ℕ) {a b:ℝ} (a0:0≤a) (b1:b≤1) (ab:a≤b):
    sameMeshCell h a b ↔ ¬∃k:ℕ,k≤2^h ∧ a<(k:ℝ)/2^h ∧ (k:ℝ)/2^h<b:=by
  let M:ℕ:=2^h
  have P:0<(M:ℝ):=by dsimp [M];positivity
  have p:0<M:=Nat.two_pow_pos _
  unfold sameMeshCell meshInterval
  rw [show (2:ℝ)^h=(M:ℝ) by simp [M]]
  change (∃j:ℕ,j<M ∧ a∈Icc ((j:ℝ)/M) (((j:ℝ)+1)/M) ∧ b∈Icc ((j:ℝ)/M) (((j:ℝ)+1)/M)) ↔ ¬∃k:ℕ,k≤M ∧ a<(k:ℝ)/M ∧ (k:ℝ)/M<b
  constructor
  · rintro ⟨j,_,⟨lo,_⟩,⟨_,hi⟩⟩ ⟨k,_,kl,kr⟩
    have low:j<k:=by exact_mod_cast (div_lt_div_iff_of_pos_right P).mp (lo.trans_lt kl)
    have high:(k:ℝ)<j+1:=(div_lt_div_iff_of_pos_right P).mp (kr.trans_le hi)
    have hk:k<j+1:=by exact_mod_cast high
    omega
  · intro miss
    by_cases at_one:a=1
    · have eq:b=1:=by linarith
      subst a;subst b
      refine ⟨M-1,by omega,?_ ,?_⟩
      all_goals constructor
      all_goals first | apply (div_le_one P).mpr;exact_mod_cast Nat.sub_le M 1 | apply (le_div_iff₀ P).mpr;rw [one_mul,Nat.cast_sub (by omega : 1≤M)];push_cast;linarith
    · let j:ℕ:=⌊a*M⌋₊
      have jm:j<M:=(Nat.floor_lt (mul_nonneg a0 P.le)).mpr (mul_lt_of_lt_one_left P (by grind))
      have l:(j:ℝ)/M≤a:=(div_le_iff₀ P).mpr (Nat.floor_le (mul_nonneg a0 P.le))
      have r:a<((j:ℝ)+1)/M:=(lt_div_iff₀ P).mpr (Nat.lt_floor_add_one _)
      have upper:b≤((j:ℝ)+1)/M:=by
        by_contra! bad
        exact miss ⟨j+1,by omega,by simpa using r,by simpa using bad⟩
      exact ⟨j,jm,⟨l,r.le⟩,l.trans ab,upper⟩

theorem cell_iff_no_separator {h:ℕ} {x y:ℝ} (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1):
    sameMeshCell h x y ↔ (¬∃j:ℕ,j≤2^h ∧ x<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<y) ∧
      (¬∃j:ℕ,j≤2^h ∧ y<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<x):=by
  rcases le_total x y with le|le
  · rw [ordered_mesh_cell h X.1 Y.2 le]
    exact ⟨fun z=>⟨z,fun ⟨_,_,a,b⟩=>(a.trans b).not_ge le⟩,And.left⟩
  · have flip:sameMeshCell h x y ↔ sameMeshCell h y x:=by
      constructor <;> rintro ⟨j,fit,A,B⟩ <;> exact ⟨j,fit,B,A⟩
    rw [flip,ordered_mesh_cell h Y.1 X.2 le]
    exact ⟨fun z=>⟨fun ⟨_,_,a,b⟩=>(a.trans b).not_ge le,z⟩,And.right⟩

theorem crossing_at_point {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    (crossing true h t ↔ ∃j:ℕ,j≤2^h ∧ f t<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<t) ∧
    (crossing false h (-t) ↔ ∃j:ℕ,j≤2^h ∧ t<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<f t):=by
  have ord:=mono_strict hf
  have e (j:ℕ) (fit:j≤2^h):
      (f t<(j:ℝ)/2^h ↔ t<point h j) ∧ ((j:ℝ)/2^h<f t ↔ point h j<t):=by
    obtain ⟨dom,val⟩:=mesh_value hf fit
    rw [←val];exact ⟨ord.lt_iff_lt T dom,ord.lt_iff_lt dom T⟩
  simp only [crossing,vout,vin,coordinate,Bool.false_eq_true,if_false,if_true,neg_lt_neg_iff]
  constructor
  · constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,(e j fit).1.mpr hi,lo⟩
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,hi,(e j fit).1.mp lo⟩
  · constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,lo,(e j fit).2.mpr hi⟩
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,lo,(e j fit).2.mp hi⟩

theorem overlap_iff_uncovered {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    (∃j:ℕ,j<2^h ∧ t∈fineOverlap h j) ↔ ¬crossing true h t ∧ ¬crossing false h (-t):=by
  have F:f t∈Icc (0:ℝ) 1:=unit_iterate hf T 1
  rw [(crossing_at_point hf h T).1,(crossing_at_point hf h T).2,and_comm,←cell_iff_no_separator T F]
  unfold sameMeshCell
  apply exists_congr
  intro j
  apply and_congr_right
  intro fit
  have l :=mesh_value (f:=f) hf fit.le
  have r :=mesh_value (f:=f) hf (show j+1≤2^h by omega)
  have ord:=mono_strict hf
  change (_ ∧ point h j≤t ∧ t≤point h (j+1)) ↔ _ ∧ (j:ℝ)/2^h≤f t ∧ f t≤((j:ℝ)+1)/2^h
  rw [←l.2,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←r.2,ord.le_iff_le l.1 T,ord.le_iff_le T r.1]
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

private def downSet (h:ℕ):Set ℝ:={t|crossing true h t}
private def upSet (h:ℕ):Set ℝ:={t|crossing false h (-t)}
private theorem crossing_open (h:ℕ):IsOpen (downSet h) ∧ IsOpen (upSet h):=by
  have d:downSet h=⋃j:Fin (2^h+1),Ioo ((j.val:ℝ)/2^h) (point h j.val):=by
    ext t
    simp only [downSet,crossing,vin,vout,coordinate,if_true,mem_ofPred_eq,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨⟨j,by omega⟩,lo,hi⟩
    · rintro ⟨⟨j,fit⟩,lo,hi⟩;exact ⟨j,by omega,lo,hi⟩
  have u:upSet h=⋃j:Fin (2^h+1),Ioo (point h j.val) ((j.val:ℝ)/2^h):=by
    ext t
    simp only [upSet,crossing,vin,vout,coordinate,Bool.false_eq_true,if_false,neg_lt_neg_iff,mem_ofPred_eq,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,fit,hi,lo⟩;exact ⟨⟨j,by omega⟩,lo,hi⟩
    · rintro ⟨⟨j,fit⟩,lo,hi⟩;exact ⟨j,by omega,hi,lo⟩
  rw [d,u];exact ⟨isOpen_iUnion (fun _=>isOpen_Ioo),isOpen_iUnion (fun _=>isOpen_Ioo)⟩

private theorem crossing_disjoint (h:ℕ):Disjoint (downSet h) (upSet h):=by
  apply Set.disjoint_left.mpr
  intro t do_ up_
  let hf:=MinkowskiConstruction.exists_question
  have unit:t∈Icc (0:ℝ) 1:=by
    obtain ⟨j,fit,lo,hi⟩:=do_
    change (j:ℝ)/2^h<t at lo
    change t<point h j at hi
    exact ⟨(by positivity : 0≤(j:ℝ)/2^h).trans lo.le,hi.le.trans (mesh_value hf fit).1.2⟩
  obtain ⟨j,_,a,b⟩:=(crossing_at_point hf h unit).1.mp do_
  obtain ⟨k,_,c,d⟩:=(crossing_at_point hf h unit).2.mp up_
  exact (a.trans b).not_ge (c.trans d).le

private theorem directed_subsets (h:ℕ) (a b:ℝ):
    (rowCover true h b a ↔ Icc a b⊆downSet h) ∧ (rowCover false h a b ↔ Icc a b⊆upSet h):=by
  refine ⟨⟨fun all_ _ ht=>all_ _ ht,fun all_ _ ht=>all_ ht⟩,?_⟩
  constructor
  · intro all_ t ht
    exact all_ (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  · intro all_ t ht
    change -b≤t ∧ t≤-a at ht
    have mem:-t∈Icc a b:=⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    have yes:crossing false h (-(-t)):=all_ mem
    rw [neg_neg] at yes
    exact yes

theorem paired_failure {a b:ℚ} (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1) (h:ℕ):
    (fastSweep true h b a=false ∧ fastSweep false h a b=false) ↔
      ∃j:ℕ,j<2^h ∧ (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty:=by
  let hf:=MinkowskiConstruction.exists_question
  let S:=Icc (a:ℝ) b
  have unit {t:ℝ} (ht:t∈S):t∈Icc (0:ℝ) 1:=
    ⟨(show 0≤(a:ℝ) by exact_mod_cast A.1).trans ht.1,ht.2.trans (by exact_mod_cast B.2)⟩
  have down:fastSweep true h b a=true ↔ S⊆downSet h:=(fast_iff_cover B A true h).trans (directed_subsets ..).1
  have up:fastSweep false h a b=true ↔ S⊆upSet h:=(fast_iff_cover A B false h).trans (directed_subsets ..).2
  constructor
  · rintro ⟨d,u⟩
    by_contra! absent
    have all_:S⊆downSet h ∪ upSet h:=by
      intro t ht
      by_contra! neither
      have nd:¬(t∈downSet h ∨ t∈upSet h):=neither
      obtain ⟨j,fit,hit⟩:=(overlap_iff_uncovered hf h (unit ht)).mpr ⟨fun y=>nd (Or.inl y),fun y=>nd (Or.inr y)⟩
      exact (show (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty from ⟨t,ht,hit⟩).ne_empty (absent j fit)
    rcases IsPreconnected.subset_or_subset (crossing_open h).1 (crossing_open h).2 (crossing_disjoint h) all_ isPreconnected_Icc with left|right
    · simpa [d] using down.mpr left
    · simpa [u] using up.mpr right
  · rintro ⟨j,fit,t,dom,hit⟩
    obtain ⟨nd,nu⟩:=(overlap_iff_uncovered hf h (unit dom)).mp ⟨j,fit,hit⟩
    exact ⟨Bool.eq_false_iff.mpr (fun yes=>nd (down.mp yes dom)),Bool.eq_false_iff.mpr (fun yes=>nu (up.mp yes dom))⟩
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def intersectsQ (s:Box) (a b:ℚ):Bool:=
  decide (max a (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b)) ≤ min b (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d)))

theorem intersects_correct (h j:ℕ) (a b:ℚ):
    intersectsQ (mesh h j) a b=true ↔ (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty:=by
  let lower:=max a (max ((j:ℚ)/2^h) (pointQ h j))
  let upper:=min b (min (((j:ℚ)+1)/2^h) (pointQ h (j+1)))
  have rat:intersectsQ (mesh h j) a b=true ↔ lower≤upper:=by
    simp only [intersectsQ,mesh,pointQ,lower,upper,Nat.cast_pow,Nat.cast_ofNat,decide_eq_true_eq]
  rw [rat,←Rat.cast_le (K:=ℝ)]
  dsimp [lower,upper,pointQ]
  push_cast
  unfold fineOverlap meshInterval point
  constructor
  · intro cmp
    refine ⟨max (a:ℝ) (max ((j:ℝ)/2^h) (((vertex h j).1:ℝ)/(vertex h j).2)),?_,?_,?_⟩
    all_goals simp only [mem_Icc,le_min_iff,max_le_iff] at *;grind
  · rintro ⟨t,⟨ta,tb⟩,⟨t1,t2⟩,⟨t3,t4⟩⟩
    apply (max_le ta (max_le t1 t3)).trans (le_min tb (le_min t2 t4))

def overlapsAt (h:ℕ) (a b:ℚ):Bool:= (List.range (2^h)).any fun j=>intersectsQ (mesh h j) a b

theorem miss_iff_overlap {a b:ℚ} (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1) (h:ℕ):
    (fastSweep true h b a=false ∧ fastSweep false h a b=false) ↔ overlapsAt h a b=true:=by
  rw [paired_failure A B]
  simp only [overlapsAt,List.any_eq_true,List.mem_range,intersects_correct]

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def overlapIndices (h:ℕ) (a b:ℚ):List ℕ:=
  let p:=⌈a*2^h⌉₊-1
  List.range' p (min (2^h) (⌊b*2^h⌋₊+1)-p)

theorem overlap_index {h j:ℕ} (fit:j<2^h) {a b:ℚ} (hit:intersectsQ (mesh h j) a b=true):
    j∈overlapIndices h a b:=by
  let M:ℕ:=2^h
  have pos:0<(M:ℚ):=by dsimp [M];positivity
  change decide (max a (max ((j:ℚ)/M) _) ≤ min b (min (((j:ℚ)+1)/M) _))=true at hit
  rw [decide_eq_true_eq] at hit
  have left:a≤((j:ℚ)+1)/M:=(le_max_left ..).trans (hit.trans ((min_le_right ..).trans (min_le_left ..)))
  have right:(j:ℚ)/M≤b:=((le_max_left ..).trans (le_max_right ..)).trans (hit.trans (min_le_left ..))
  have ca:⌈a*M⌉₊≤j+1:=Nat.ceil_le.mpr (by simpa using (le_div_iff₀ pos).mp left)
  have fl:j≤⌊b*M⌋₊:=Nat.le_floor ((div_le_iff₀ pos).mp right)
  simp only [overlapIndices,List.mem_range'_1]
  change ⌈a*(2:ℚ)^h⌉₊-1≤j ∧ j<⌈a*(2:ℚ)^h⌉₊-1+(min (2^h) (⌊b*(2:ℚ)^h⌋₊+1)-(⌈a*(2:ℚ)^h⌉₊-1))
  simp only [M,Nat.cast_pow,Nat.cast_ofNat] at ca fl
  omega

def overlapScan (h:ℕ) (a b:ℚ):Bool:=(overlapIndices h a b).any fun j=>intersectsQ (mesh h j) a b

theorem clipped_overlap_eq (h:ℕ) (a b:ℚ):overlapScan h a b=overlapsAt h a b:=by
  apply Bool.eq_iff_iff.mpr
  simp only [overlapScan,overlapsAt,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨j,inside,hit⟩
    simp only [overlapIndices,List.mem_range'_1] at inside
    exact ⟨j,by omega,hit⟩
  · rintro ⟨j,bound,hit⟩;exact ⟨j,overlap_index bound hit,hit⟩

def clearCode (V:ℕ→ℕ→ℕ×ℕ) (h p q a b:ℕ):Bool:=
  let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))))

theorem clear_code_pair {h p q a b:ℕ} (valid:clearCode vertex h p q a b=true):
    scanCode vertex true h a b p q=true ∨ scanCode vertex false h p q a b=true:=by
  have eq:clearCode vertex h p q a b=(decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !overlapScan h ((p:ℚ)/q) ((a:ℚ)/b)):=by
    simp only [clearCode,overlapScan,overlapIndices,intersectsQ,mesh,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq,clipped_overlap_eq] at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at valid
  obtain ⟨⟨Q,B,P,A⟩,miss⟩:=valid
  have unit (j k:ℕ) (K:0<k) (J:j≤k):(j:ℚ)/k∈Icc 0 1:=
    ⟨by positivity,(div_le_one (by exact_mod_cast K)).mpr (by exact_mod_cast J)⟩
  have H:=miss_iff_overlap (unit p q Q P) (unit a b B A) h
  rw [scan_code_eq,scan_code_eq]
  simp only [Q,B,P,A,true_and,decide_true,Bool.true_and]
  grind
end MinkowskiSeparation.LevelTest

namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth
theorem graph_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i<2^n) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    t∈fineOverlap n i ↔ t∈meshInterval n i ∧ f t∈meshInterval n i:=by
  have l:=mesh_value hf fit.le
  have r:=mesh_value hf (show i+1≤2^n by omega)
  have ord:=mono_strict hf
  change (_ ∧ point n i≤t ∧ t≤point n (i+1)) ↔ _ ∧ (i:ℝ)/2^n≤f t ∧ f t≤((i:ℝ)+1)/2^n
  rw [←l.2,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←r.2,ord.le_iff_le l.1 T,ord.le_iff_le T r.1]

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh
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

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

theorem central_ray_overlap {m i:ℕ} (fit:i+1<2^m) (k:ℕ):
    let j:=i+1;let J:=2^k*j;let h:=m+k;let M:ℝ:=2^m
    let z:ℝ:=j/M;let C:=point m j;let q:ℝ:=(vertex m j).2
    let b:ℝ:=(vertex m i).2;let d:ℝ:=(vertex m (i+2)).2;let e:ℝ:=1/2^h
    ((fineOverlap h (J-1)).Nonempty ↔ C-z≤1/(q*(b+k*q)) ∧ z-C≤e) ∧
    ((fineOverlap h J).Nonempty ↔ z-C≤1/(q*(d+k*q)) ∧ C-z≤e):=by
  dsimp only
  let j:=i+1;let J:=2^k*j;let h:=m+k
  have jp:0<J:=Nat.mul_pos (Nat.two_pow_pos k) (by dsimp [j];omega)
  have size:J<2^h:=by dsimp [J,j,h];rw [pow_add,mul_comm (2^m)];exact Nat.mul_lt_mul_of_pos_left fit (Nat.two_pow_pos _)
  have prev:J-1+1=J:=by omega
  obtain ⟨vl,vc,vr⟩:=fan_vertices m i k
  change vertex h (J-1)=_ at vl
  change vertex h J=_ at vc
  change vertex h (J+1)=_ at vr
  have mid:point h J=point m j:=by dsimp only [point];rw [vc]
  have D:(J:ℝ)/2^h=(j:ℝ)/2^m:=by dsimp [J,h];push_cast;rw [pow_add];field_simp
  have wl:=width h (J-1) (by omega)
  have wr:=width h J size
  rw [prev,mid,vl,vc] at wl
  rw [mid,vc,vr] at wr
  simp only [fanNeighbor,Nat.cast_add,Nat.cast_mul] at wl wr
  have dyLeft:((J-1:ℕ):ℝ)/2^h=(j:ℝ)/2^m-1/2^h:=by rw [Nat.cast_sub jp,Nat.cast_one,sub_div,D]
  have dyRight:(((J:ℝ)+1)/2^h)=(j:ℝ)/2^m+1/2^h:=by rw [add_div,D]
  have eqLeft:(((J-1:ℕ):ℝ)+1)/2^h=(j:ℝ)/2^m:=by rw [Nat.cast_sub jp,Nat.cast_one,sub_add_cancel,D]
  have intervals (a b c d:ℝ) (ab:a≤b) (cd:c≤d):(Icc a b ∩ Icc c d).Nonempty ↔ a≤d ∧ c≤b:=by
    constructor
    · rintro ⟨t,⟨at_,tb⟩,ct,td⟩;exact ⟨at_.trans td,ct.trans tb⟩
    · rintro ⟨ad,cb⟩;exact ⟨max a c,⟨le_max_left ..,max_le ab cb⟩,le_max_right ..,max_le ad cd⟩
  have pl:point h (J-1)≤point h J:=by rw [mid];apply sub_nonneg.mp;rw [wl];positivity
  have pr:point h J≤point h (J+1):=by rw [mid];apply sub_nonneg.mp;rw [wr];positivity
  change ((fineOverlap h (J-1)).Nonempty ↔ _) ∧ ((fineOverlap h J).Nonempty ↔ _)
  unfold fineOverlap meshInterval
  rw [prev,intervals _ _ _ _ (by gcongr;linarith) pl,intervals _ _ _ _ (by gcongr;linarith) pr,
    dyLeft,eqLeft,D,dyRight,mid]
  rw [mul_comm _ ((vertex m (i+1)).2:ℝ)] at wl
  dsimp only [j,h] at *
  constructor <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b,wl,wr]
end MinkowskiSeparation.LevelTest

namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def rayDet (m j:ℕ):ℤ:=(2:ℤ)^m*(vertex m j).1-(j:ℤ)*(vertex m j).2

private theorem cancel_bound (v x y u:ℝ) (X:0<x) (Y:0<y) (U:0<u):
    v/(x*y)≤1/(x*u) ↔ v*u≤y:=by
  rw [div_le_div_iff₀ (mul_pos X Y) (mul_pos X U),one_mul,show v*(x*u)=x*(v*u) by ring,mul_le_mul_iff_right₀ X]

theorem signed_ray_law {m i:ℕ} (fit:i+1<2^m) (k:ℕ):
    let j:=i+1;let J:=2^k*j;let D:=rayDet m j;let M:ℤ:=2^m
    let q:ℤ:=(vertex m j).2;let b:ℤ:=(vertex m i).2;let d:ℤ:=(vertex m (i+2)).2
    ((fineOverlap (m+k) (J-1)).Nonempty ↔ D*(b+k*q)≤M ∧ (-D)*2^k≤q) ∧
    ((fineOverlap (m+k) J).Nonempty ↔ (-D)*(d+k*q)≤M ∧ D*2^k≤q):=by
  dsimp only
  let j:=i+1
  let M:ℝ:=2^m
  let q:ℝ:=(vertex m j).2
  let p:ℝ:=(vertex m j).1
  let b:ℝ:=(vertex m i).2
  let d:ℝ:=(vertex m (i+2)).2
  let D:ℝ:=rayDet m j
  have Q:0<q:=by dsimp only [q];exact_mod_cast positive m j
  have B:0<b:=by dsimp only [b];exact_mod_cast positive m i
  have R:0<d:=by dsimp only [d];exact_mod_cast positive m (i+2)
  have P:0<M:=by dsimp [M];positivity
  have K:0<(2:ℝ)^k:=by positivity
  have Z:D=M*p-j*q:=by simp [D,M,p,q,rayDet]
  have disp:point m j-(j:ℝ)/M=D/(M*q):=by
    change p/q-(j:ℝ)/M=_
    rw [Z];field_simp
  have nd:(j:ℝ)/M-point m j=(-D)/(M*q):=by rw [neg_div,←disp];ring
  have E:=central_ray_overlap fit k
  dsimp only at E
  change ((_ ↔ point m j-(j:ℝ)/M≤1/(q*(b+k*q)) ∧ (j:ℝ)/M-point m j≤1/(2:ℝ)^(m+k)) ∧
    (_ ↔ (j:ℝ)/M-point m j≤1/(q*(d+k*q)) ∧ point m j-(j:ℝ)/M≤1/(2:ℝ)^(m+k))) at E
  rw [disp,nd,pow_add] at E
  have L (x t:ℝ) (pos:0<t):x/(M*q)≤1/(q*t) ↔ x*t≤M:=by rw [mul_comm M q];exact cancel_bound x q M t Q P pos
  rw [L D _ (by positivity),L (-D) _ (by positivity),cancel_bound (-D) M q _ P Q K,cancel_bound D M q _ P Q K] at E
  dsimp only [D,M,b,d,q,j] at E
  exact_mod_cast E

theorem ray_cutoffs {m i:ℕ} (fit:i+1<2^m) (k:ℕ) (delta:rayDet m (i+1)≠0):
    let j:=i+1;let J:=2^k*j;let M:=2^m;let q:=(vertex m j).2
    M≤k*q → q<2^k → fineOverlap (m+k) (J-1)=∅ ∧ fineOverlap (m+k) J=∅:=by
  dsimp only
  intro far near
  obtain ⟨L,R⟩:=signed_ray_law fit k
  try dsimp only at L R
  have B:0<((vertex m i).2:ℤ):=by exact_mod_cast positive m i
  have S:0<((vertex m (i+2)).2:ℤ):=by exact_mod_cast positive m (i+2)
  have Q:0<((vertex m (i+1)).2:ℤ):=by exact_mod_cast positive m (i+1)
  have F:(2:ℤ)^m≤(k:ℤ)*(vertex m (i+1)).2:=by exact_mod_cast far
  have N:((vertex m (i+1)).2:ℤ)<(2:ℤ)^k:=by exact_mod_cast near
  have n:(0:ℤ)≤(2:ℤ)^k:=by positivity
  have nk:0≤(k:ℤ)*(vertex m (i+1)).2:=by positivity
  by_cases sign:0<rayDet m (i+1)
  · have h:1≤rayDet m (i+1):=by omega
    refine ⟨Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_),Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_)⟩
    · have x:=(L.mp hit).1
      have G:=mul_le_mul_of_nonneg_right h (add_nonneg B.le nk)
      nlinarith only [x,F,B,G]
    · have x:=(R.mp hit).2;nlinarith only [x,N,mul_le_mul_of_nonneg_right h n]
  · have h:1≤ -rayDet m (i+1):=by omega
    refine ⟨Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_),Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_)⟩
    · have x:=(L.mp hit).2;nlinarith only [x,N,mul_le_mul_of_nonneg_right h n]
    · have x:=(R.mp hit).1
      have G:=mul_le_mul_of_nonneg_right h (add_nonneg S.le nk)
      nlinarith only [x,F,S,G]
end MinkowskiSeparation.LevelTest

namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def linearStop (M A q v:ℕ):ℕ:=if v≤M/A then (M/A-v)/q+1 else 0
def binaryStop (q A:ℕ):ℕ:=if A≤q then Nat.log 2 (q/A)+1 else 0

theorem before_linear {M A q v k:ℕ} (ap:0<A) (qp:0<q):
    k<linearStop M A q v ↔ A*(v+k*q)≤M:=by
  rw [mul_comm A,←Nat.le_div_iff_mul_le ap]
  unfold linearStop
  split
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le qp];omega
  · omega

theorem before_binary {q A k:ℕ} (ap:0<A):k<binaryStop q A ↔ A*2^k≤q:=by
  rw [mul_comm A,←Nat.le_div_iff_mul_le ap]
  unfold binaryStop
  split
  · rename_i small
    rw [Nat.lt_succ_iff,Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.div_pos small ap).ne']
  · rename_i gt
    rw [Nat.div_eq_of_lt (by omega)]
    have P:=Nat.two_pow_pos k
    omega

def rayStops (m i:ℕ):ℕ×ℕ:=
  let j:=i+1;let D:=rayDet m j;let A:=D.natAbs;let q:=(vertex m j).2
  if 0<D then (linearStop (2^m) A q (vertex m i).2,binaryStop q A)
  else (binaryStop q A,linearStop (2^m) A q (vertex m (i+2)).2)

theorem first_empty_rays {m i:ℕ} (fit:i+1<2^m) (nz:rayDet m (i+1)≠0) (k:ℕ):
    let J:=2^k*(i+1);let stops:=rayStops m i
    ((fineOverlap (m+k) (J-1)).Nonempty ↔ k<stops.1) ∧
    ((fineOverlap (m+k) J).Nonempty ↔ k<stops.2):=by
  dsimp only
  let D:=rayDet m (i+1)
  let A:=D.natAbs
  let q:ℕ:=(vertex m (i+1)).2
  have qp:0<q:=positive _ _
  have ap:0<A:=Int.natAbs_pos.mpr nz
  obtain ⟨L,R⟩:=signed_ray_law fit k
  rw [L,R]
  by_cases pos:0<D
  · have cast:(A:ℤ)=D:=by rw [show (A:ℤ)=|D| from Int.natCast_natAbs D,abs_of_pos pos]
    simp only [rayStops,show 0<rayDet m (i+1) from pos,if_true]
    rw [before_linear ap qp,before_binary ap]
    have neg: -D≤0:=by omega
    constructor
    · have auto:(-D)*2^k≤q:=(mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
      change (D*_≤_ ∧ (-D)*_≤_) ↔ _
      rw [and_iff_left auto,←cast]
      exact_mod_cast Iff.rfl
    · have auto:(-D)*((vertex m (i+2)).2+k*(q:ℤ))≤2^m:=(mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
      change ((-D)*_≤_ ∧ D*_≤_) ↔ _
      rw [and_iff_right auto,←cast]
      exact_mod_cast Iff.rfl
  · have neg:D<0:=by have ne:D≠0:=nz;omega
    have cast:(A:ℤ)= -D:=by rw [show (A:ℤ)=|D| from Int.natCast_natAbs D,abs_of_neg neg]
    simp only [rayStops,show ¬0<rayDet m (i+1) from pos,if_false]
    rw [before_binary ap,before_linear ap qp]
    constructor
    · have auto:D*((vertex m i).2+k*(q:ℤ))≤2^m:=(mul_nonpos_of_nonpos_of_nonneg neg.le (by positivity)).trans (by positivity)
      change (D*_≤_ ∧ (-D)*_≤_) ↔ _
      rw [and_iff_right auto,←cast]
      exact_mod_cast Iff.rfl
    · have auto:D*2^k≤q:=(mul_nonpos_of_nonpos_of_nonneg neg.le (by positivity)).trans (by positivity)
      change ((-D)*_≤_ ∧ D*_≤_) ↔ _
      rw [and_iff_left auto,←cast]
      exact_mod_cast Iff.rfl

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem dyadic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {m i:ℕ} (fit:i+1<2^m) (nz:rayDet m (i+1)≠0):
    let z:ℝ:=(i+1:ℕ)/2^m;let stops:=rayStops m i
    ∀x∈Icc (z-1/2^(m+stops.1)) (z+1/2^(m+stops.2)),f x≠x:=by
  let j:=i+1;let z:ℝ:=(j:ℝ)/2^m
  let L:=(rayStops m i).1;let R:=(rayStops m i).2
  dsimp only
  intro x mem fixed
  have lp (k:ℕ):0<2^k*j:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [j];omega)
  have size (k:ℕ):2^k*j<2^(m+k):=by rw [pow_add,mul_comm (2^m)];exact Nat.mul_lt_mul_of_pos_left fit (Nat.two_pow_pos _)
  have center (k:ℕ):((2^k*j:ℕ):ℝ)/2^(m+k)=z:=by dsimp [z];push_cast;rw [pow_add];field_simp
  have elim (k t:ℕ) (bound:t<2^(m+k)) (dy:x∈meshInterval (m+k) t) (empty:¬(fineOverlap (m+k) t).Nonempty):False:=by
    have h:x∈Icc (0:ℝ) 1:=⟨(by positivity : 0≤(t:ℝ)/2^(m+k)).trans dy.1,dy.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast bound : (t:ℝ)+1≤2^(m+k)))⟩
    exact empty ⟨x,(graph_cell hf bound h).mpr ⟨dy,by rwa [fixed]⟩⟩
  by_cases le:x≤z
  · have none:=((first_empty_rays fit nz L).1.not).mpr (lt_irrefl L)
    apply elim L (2^L*j-1) (by have g:=size L;omega) _ none
    change ((2^L*j-1:ℕ):ℝ)/2^(m+L)≤x ∧ x≤(((2^L*j-1:ℕ):ℝ)+1)/2^(m+L)
    rw [Nat.cast_sub (lp L),Nat.cast_one,sub_add_cancel,sub_div,center]
    exact ⟨mem.1,le⟩
  · have none:=((first_empty_rays fit nz R).2.not).mpr (lt_irrefl R)
    apply elim R (2^R*j) (size R) _ none
    change ((2^R*j:ℕ):ℝ)/2^(m+R)≤x ∧ x≤(((2^R*j:ℕ):ℝ)+1)/2^(m+R)
    rw [add_div,center]
    exact ⟨le_of_not_ge le,mem.2⟩

end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def rayCode (V:ℕ→ℕ→ℕ×ℕ) (m i p q a b:ℕ):Bool:=
  let j:=i+1;let v:=V m j;let D:ℤ:=(2:ℤ)^m*v.1-(j:ℤ)*v.2;let A:=D.natAbs
  let t:=fun w:ℕ=>if w≤2^m/A then (2^m/A-w)/v.2+1 else 0
  let k:=if A≤v.2 then Nat.log 2 (v.2/A)+1 else 0
  let s:=if 0<D then (t (V m i).2,k) else (k,t (V m (i+2)).2)
  let z:ℚ:=(j:ℚ)/2^m
  decide (j<2^m ∧ D≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2))

theorem empty_code_late {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q a b:ℕ}
    (Q:0<q) (B:0<b) (P:p≤q) (A:a≤b)
    (free:∀t∈Icc ((p:ℝ)/q) ((a:ℝ)/b),f t≠t) (base:ℕ):
    ∃d:ℕ,clearCode vertex (base+(d+1)) p q a b=true:=by
  let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b
  let S:=Icc ((p:ℝ)/q) ((a:ℝ)/b)
  have unit:S⊆Icc (0:ℝ) 1:=fun t ht=>⟨(by positivity : 0≤(p:ℝ)/q).trans ht.1,
    ht.2.trans ((div_le_one (by exact_mod_cast B)).mpr (by exact_mod_cast A))⟩
  have cont:ContinuousOn (fun t=>|f t-t|) S:=((hf.1.mono unit).sub continuousOn_id).abs
  obtain ⟨gap,pos,G⟩:=isCompact_Icc.exists_forall_le' cont (a:=0) (fun t ht=>abs_pos.mpr (sub_ne_zero.mpr (free t ht)))
  obtain ⟨d,H⟩:=exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℝ)<1)
  let h:=base+(d+1)
  have small:1/(2:ℝ)^h<gap:=by
    have le:(1/2:ℝ)^h≤(1/2:ℝ)^d:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [h];omega)
    simpa [div_pow] using le.trans_lt H
  have miss:overlapsAt h l u=false:=by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,fit,hit⟩:=List.any_eq_true.mp yes
    obtain ⟨x,mem,inbox⟩:=(intersects_correct ..).mp hit
    have X:x∈S:=by simpa [S,l,u] using mem
    obtain ⟨xd,fd⟩:=(graph_cell hf (List.mem_range.mp fit) (unit X)).mp inbox
    change (j:ℝ)/2^h≤x ∧ x≤((j:ℝ)+1)/2^h at xd
    change (j:ℝ)/2^h≤f x ∧ f x≤((j:ℝ)+1)/2^h at fd
    rw [add_div] at xd fd
    have close:|f x-x|≤1/2^h:=abs_le.mpr ⟨by linarith only [xd.2,fd.1],by linarith only [fd.2,xd.1]⟩
    exact (G x X).not_gt (close.trans_lt small)
  have eq:clearCode vertex h p q a b=(decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !overlapScan h l u):=by
    simp only [clearCode,overlapScan,overlapIndices,intersectsQ,mesh,l,u,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨d,by rw [eq,clipped_overlap_eq,miss];simp [Q,B,P,A]⟩

theorem ray_code_clears (m i p q a b base:ℕ) (pass:rayCode vertex m i p q a b=true):
    ∃d:ℕ,clearCode vertex (base+(d+1)) p q a b=true:=by
  let z:ℚ:=((i+1:ℕ):ℚ)/2^m
  let s:=rayStops m i
  change decide (i+1<2^m ∧ rayDet m (i+1)≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2))=true at pass
  obtain ⟨fit,nz,Q,B,P,A,left,right⟩:=of_decide_eq_true pass
  let hf:=MinkowskiConstruction.exists_question
  apply empty_code_late hf Q B P A _ base
  intro x mem
  apply dyadic_gap hf fit nz x
  have L:=Rat.cast_le (K:=ℝ) |>.mpr left
  have R:=Rat.cast_le (K:=ℝ) |>.mpr right
  dsimp only [z,s] at L R
  push_cast at L R
  push_cast
  exact ⟨L.trans mem.1,mem.2.trans R⟩
end MinkowskiSeparation.LevelTest

open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth MinkowskiSeparation.LevelTest
theorem OMA.solution:OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:=by
  intro m i p q a b base pass
  change rayCode vertexCode m i p q a b=true at pass
  change ∃d:ℕ,clearCode vertexCode (base+(d+1)) p q a b=true
  have eq:vertexCode=vertex:=funext (fun n=>funext (vertexCode_eq n))
  rw [eq] at pass ⊢
  exact ray_code_clears m i p q a b base pass
