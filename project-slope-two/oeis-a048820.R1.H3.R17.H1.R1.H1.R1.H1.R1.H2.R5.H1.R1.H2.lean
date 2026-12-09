import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
end MinkowskiLocalSlopes.Mesh.Blocks.Base32
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

-- CapturedTuple
namespace CapturedTuple
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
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
theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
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
theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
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
theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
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
theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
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

-- DyadicMesh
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
theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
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

-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh

-- RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820
noncomputable def indexAt (y : ℝ) (n : ℕ) : ℕ := ⌊(2:ℝ)^n*y⌋₊
end MinkowskiLocalSlopes.Mesh.Blocks

-- DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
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

-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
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
theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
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
theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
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
theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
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

-- SeparationMesh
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

-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
end MinkowskiSeparation.CenterGrowth

-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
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
end MinkowskiLocalSlopes.Mesh.Orbit

-- NontrivialFixedIrrational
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

-- LocalRationalEvidence
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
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

-- RealFareyConjugacy
namespace MinkowskiSeparation.Chart
open OMA.S_oeis_a048820 Set
noncomputable def frac (s:Box) (u v:ℝ) := ((s.a:ℝ)*u+s.c*v)/((s.b:ℝ)*u+s.d*v)
def ChartLaw (s:Box) := ∀ f:ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ u v:ℝ,0≤u → 0≤v → 0<u+v →
  (s.m:ℝ)*f (frac s u v)=s.j+f (v/(u+v))
theorem lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f (v/((u+v)+v))=f (v/(u+v)) := by
  let t:=v/(u+v)
  have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith)⟩
  have e : t/(1+t)=v/((u+v)+v):=by
    dsimp [t]; field_simp [hp.ne',show u+v+v≠0 by linarith]
  have a:=hf.2.2.2.2 t ht
  rw [e] at a;linarith
theorem upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f ((u+v)/(u+(u+v)))=1+f (v/(u+v)) := by
  have qp:0<u+(u+v):=by linarith
  have a:=lower hf hv hu (by linarith : 0<v+u)
  have hz:u/(v+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hw:u/((v+u)+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have e : 1-u/(v+u)=v/(u+v):=by field_simp [hp.ne',show v+u≠0 by linarith];ring
  have g : 1-u/((v+u)+u)=(u+v)/(u+(u+v)):=by field_simp [qp.ne',show v+u+u≠0 by linarith];ring
  have s:=hf.2.2.2.1 _ hz
  have r:=hf.2.2.2.1 _ hw
  rw [e] at s;rw [g] at r;linarith
theorem child_left {s:Box} (h:ChartLaw s) : ChartLaw s.left := by
  intro f hf u v hu hv hp
  have a:=h f hf (u+v) v hp.le hv (by linarith)
  have e:frac s.left u v=frac s (u+v) v:=by unfold frac;simp only [Box.left,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.left,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,lower hf hu hv hp]
theorem child_right {s:Box} (h:ChartLaw s) : ChartLaw s.right := by
  intro f hf u v hu hv hp
  have a:=h f hf u (u+v) hu hp.le (by linarith)
  have e:frac s.right u v=frac s u (u+v):=by unfold frac;simp only [Box.right,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.right,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [a,upper hf hu hv hp]
theorem mesh_conjugacy (n i:ℕ) (hi:i<2^n) : ChartLaw (mesh n i) := by
  induction n generalizing i with
  | zero=>
    have e:i=0:=by simpa using hi
    subst i;rw [mesh_zero]
    intro f hf u v _ _ _
    simp [root,frac]
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at hi;omega
    by_cases even:i%2=0
    · have e : i=2*(i/2):=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
      rw [box_];exact child_left (ih _ small)
    · have e : i=2*(i/2)+1:=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
      rw [box_];exact child_right (ih _ small)
end MinkowskiSeparation.Chart

-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
end MinkowskiSeparation.Bisection

-- SignedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]
end MinkowskiSeparation.Bisection

-- HalfLocal
namespace OMA.P_oeis_a048820_R1_H2
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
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
lemma iter_left {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    f (1 / (b + n)) = f (1 / b) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < b + n := by positivity
    have ht : 1 / (b + n) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hd).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hh := hf.2.2.2.2 _ ht
    have he : (1 / (b + n)) / (1 + 1 / (b + n)) = 1 / (b + (n + 1 : ℕ)) := by
      push_cast; field_simp; ring
    rw [he, ih] at hh
    rw [hh, pow_succ]; ring
lemma minkSmall {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 4) : f x < x := by
  have hfour : 4 ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith)
  let n := ⌊1 / x - 1⌋₊
  let b : ℝ := 1 / x - n
  have hn : 3 ≤ n := Nat.le_floor (by change (3 : ℝ) ≤ 1 / x - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / x - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / x - 1)]
  have he : b + n = 1 / x := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv := iter_left hf b hb n
  rw [he, one_div_one_div] at hv
  have hpow : ∀ k : ℕ, 3 ≤ k → (k : ℝ) + 2 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : (1 / x) < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  calc f x = f (1 / b) / 2 ^ n := hv
    _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
    _ < x := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hx).mp h2
      linarith
lemma minkHigh {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx1 : 4 / 9 ≤ x) (hx2 : x < 1 / 2) : x < f x := by
  have h1x : 0 < 1 - x := by linarith
  let v := (1 - 2 * x) / (1 - x)
  have hv_pos : 0 < v := div_pos (by linarith) h1x
  have hv_le : v ≤ 1 / 5 := by
    dsimp [v]; rw [div_le_iff₀ h1x]; linarith
  have hfive : 5 ≤ 1 / v := (le_div_iff₀ hv_pos).2 (by linarith)
  let n := ⌊1 / v - 1⌋₊
  let b : ℝ := 1 / v - n
  have hn : 4 ≤ n := Nat.le_floor (by change (4 : ℝ) ≤ 1 / v - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / v - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / v - 1)]
  have he : b + n = 1 / v := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv_eq := iter_left hf b hb n
  rw [he, one_div_one_div] at hv_eq
  have hpow : ∀ k : ℕ, 4 ≤ k → 2 * (k : ℝ) + 3 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : 2 * (1 / v) - 1 < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hfv_lt : f v < v / (2 - v) := by
    have h2v : 0 < 2 - v := by linarith
    calc f v = f (1 / b) / 2 ^ n := hv_eq
      _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
      _ < v / (2 - v) := by
        rw [div_lt_div_iff₀ h2pos h2v]
        have hmul2 : (2 - v) / v < 2 ^ n := by
          have : (2 - v) / v = 2 * (1 / v) - 1 := by field_simp [hv_pos.ne']
          linarith
        have := (div_lt_iff₀ hv_pos).mp hmul2
        linarith
  have h1v_mem : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL : (1 - v) / (1 + (1 - v)) = x := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have hfx : f x = (1 - f v) / 2 := by
    rw [← hL, hf.2.2.2.2 _ h1v_mem, hf.2.2.2.1 v ⟨by linarith, by linarith⟩]
  have hxv : x = (1 - v) / (2 - v) := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have h2v : 0 < 2 - v := by linarith
  rw [hfx, hxv]
  have h1 : (1 - v / (2 - v)) / 2 = (1 - v) / (2 - v) := by field_simp [h2v.ne']; ring
  linarith
lemma of_L {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (a / (1 + a)) (b / (1 + b)), f x ∈ Icc (lo / 2) (hi / 2) := by
  intro x hx
  have hx1 : x < 1 := by
    have : b / (1 + b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [hb.1]) (by norm_num)]; linarith [hb.2]
    linarith [hx.2]
  have h1x : 0 < 1 - x := by linarith
  let t := x / (1 - x)
  have hta : a ≤ t := by
    dsimp [t]; rw [le_div_iff₀ h1x]
    have h1 := (div_le_iff₀ (by linarith [ha.1] : 0 < 1 + a)).mp hx.1
    linarith
  have htb : t ≤ b := by
    dsimp [t]; rw [div_le_iff₀ h1x]
    have h2 := (le_div_iff₀ (by linarith [hb.1] : 0 < 1 + b)).mp hx.2
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hLt : t / (1 + t) = x := by
    apply (div_eq_iff (by linarith [ht01.1] : 1 + t ≠ 0)).2
    dsimp [t]; field_simp; ring
  have hft := h t ⟨hta, htb⟩
  rw [← hLt, hf.2.2.2.2 t ht01]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩
lemma of_R {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (1 / (2 - a)) (1 / (2 - b)), f x ∈ Icc ((1 + lo) / 2) ((1 + hi) / 2) := by
  intro x hx
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let t := 2 - 1 / x
  have hta : a ≤ t := by
    dsimp [t]
    have h1 := (div_le_iff₀ h2a).mp hx.1
    have : 1 / x ≤ 2 - a := (div_le_iff₀ hxpos).mpr (by linarith)
    linarith
  have htb : t ≤ b := by
    dsimp [t]
    have h2 := (le_div_iff₀ h2b).mp hx.2
    have : 2 - b ≤ 1 / x := (le_div_iff₀ hxpos).mpr (by linarith)
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL1t : (1 - t) / (1 + (1 - t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h1t.1 (by linarith [h1t.1]), (div_le_one (by linarith [h1t.1])).mpr (by linarith)⟩
  have hRt : 1 - (1 - t) / (1 + (1 - t)) = x := by
    dsimp [t]; field_simp [hxpos.ne']; ring
  have hft := h t ⟨hta, htb⟩
  have hfx : f x = (1 + f t) / 2 := by
    rw [← hRt, hf.2.2.2.1 _ hL1t, hf.2.2.2.2 _ h1t, hf.2.2.2.1 t ht01]; ring
  rw [hfx]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩
lemma band_le {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : hi < a) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).2; linarith [hx.1]
lemma band_ge {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : b < lo) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).1; linarith [hx.2]
end OMA.P_oeis_a048820_R1_H2
theorem OMA.half_localization : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  have h01 := OMA.P_oeis_a048820_R1_H2.minkRange hf
  have hL := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_L hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  have hR := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_R hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  -- Build needed Stern-Brocot intervals
  have iL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), f t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num] using
      hL (by norm_num) (by norm_num) h01
  have iR : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, f t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) h01
  have iLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), f t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iL
  have iRL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (2 / 3), f t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iL
  have iRR : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, f t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) iR
  have iLRL : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5), f t ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRL
  have iLRR : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), f t ∈ Set.Icc (3 / 8 : ℝ) (1 / 2) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iRR
  -- [1/4, 2/7] = LLRL
  have b1 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (2 / 7), f t ∈ Set.Icc (1 / 8 : ℝ) (3 / 16) := by
    simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iLRL
  -- [2/7, 1/3] = LLRR
  have b2 : ∀ t ∈ Set.Icc (2 / 7 : ℝ) (1 / 3), f t ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := by
    simpa only [show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iLRR
  -- [1/3, 3/8] = LRLL
  have iRLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), f t ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
      hR (by norm_num) (by norm_num) iLL
  have b3 : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (3 / 8), f t ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iRLL
  -- [3/8, 5/13] = LRLRL and [5/13, 2/5] = LRLRR
  have iRLRL : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (5 / 8), f t ∈ Set.Icc (5 / 8 : ℝ) (11 / 16) := by
    simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num,
      show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iLRL
  have iRLRR : ∀ t ∈ Set.Icc (5 / 8 : ℝ) (2 / 3), f t ∈ Set.Icc (11 / 16 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iLRR
  have b4 : ∀ t ∈ Set.Icc (3 / 8 : ℝ) (5 / 13), f t ∈ Set.Icc (5 / 16 : ℝ) (11 / 32) := by
    simpa only [show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num, show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num,
      show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num, show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRL
  have b5 : ∀ t ∈ Set.Icc (5 / 13 : ℝ) (2 / 5), f t ∈ Set.Icc (11 / 32 : ℝ) (3 / 8) := by
    simpa only [show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRR
  -- [2/5, 7/17] = LRRLLL and [7/17, 5/12] = LRRLLR
  have iRRLLL : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (7 / 10), f t ∈ Set.Icc (3 / 4 : ℝ) (25 / 32) := by
    have iRLLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 7), f t ∈ Set.Icc (1 / 2 : ℝ) (9 / 16) := by
      have iLLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), f t ∈ Set.Icc (0 : ℝ) (1 / 8) := by
        simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num,
          show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using
          hL (by norm_num) (by norm_num) iLL
      simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num] using
        hR (by norm_num) (by norm_num) iLLL
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLL
  have iLR : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), f t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iR
  have iRRLLR : ∀ t ∈ Set.Icc (7 / 10 : ℝ) (5 / 7), f t ∈ Set.Icc (25 / 32 : ℝ) (13 / 16) := by
    have iRLLR : ∀ t ∈ Set.Icc (4 / 7 : ℝ) (3 / 5), f t ∈ Set.Icc (9 / 16 : ℝ) (5 / 8) := by
      have iLLR : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 3), f t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := by
        simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
          show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
          hL (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
        show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iLLR
    simpa only [show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num, show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num,
      show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num, show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLR
  have b6 : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (7 / 17), f t ∈ Set.Icc (3 / 8 : ℝ) (25 / 64) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLL
  have b7 : ∀ t ∈ Set.Icc (7 / 17 : ℝ) (5 / 12), f t ∈ Set.Icc (25 / 64 : ℝ) (13 / 32) := by
    simpa only [show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num, show (5 / 7 : ℝ) / (1 + 5 / 7) = 5 / 12 by norm_num,
      show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num, show (13 / 16 : ℝ) / 2 = 13 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLR
  -- [3/7, 10/23] = LRRRLLL, [10/23, 7/16] = LRRRLLR, [7/16, 4/9] = LRRRLR
  have iRRRLLL : ∀ t ∈ Set.Icc (3 / 4 : ℝ) (10 / 13), f t ∈ Set.Icc (7 / 8 : ℝ) (57 / 64) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num, show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num,
      show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num, show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLL
  have iRRRLLR : ∀ t ∈ Set.Icc (10 / 13 : ℝ) (7 / 9), f t ∈ Set.Icc (57 / 64 : ℝ) (29 / 32) := by
    simpa only [show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num, show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num,
      show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num, show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLR
  have iRRRLR : ∀ t ∈ Set.Icc (7 / 9 : ℝ) (4 / 5), f t ∈ Set.Icc (29 / 32 : ℝ) (15 / 16) := by
    have iRRLR : ∀ t ∈ Set.Icc (5 / 7 : ℝ) (3 / 4), f t ∈ Set.Icc (13 / 16 : ℝ) (7 / 8) := by
      have iRLR : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (2 / 3), f t ∈ Set.Icc (5 / 8 : ℝ) (3 / 4) := by
        simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
          show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
          hR (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num, show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num,
        show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num, show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iRLR
    simpa only [show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num, show (1 : ℝ) / (2 - 3 / 4) = 4 / 5 by norm_num,
      show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num, show (1 + (7 / 8 : ℝ)) / 2 = 15 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLR
  have b8 : ∀ t ∈ Set.Icc (3 / 7 : ℝ) (10 / 23), f t ∈ Set.Icc (7 / 16 : ℝ) (57 / 128) := by
    simpa only [show (3 / 4 : ℝ) / (1 + 3 / 4) = 3 / 7 by norm_num, show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num,
      show (7 / 8 : ℝ) / 2 = 7 / 16 by norm_num, show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLL
  have b9 : ∀ t ∈ Set.Icc (10 / 23 : ℝ) (7 / 16), f t ∈ Set.Icc (57 / 128 : ℝ) (29 / 64) := by
    simpa only [show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num, show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num,
      show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num, show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLR
  have b10 : ∀ t ∈ Set.Icc (7 / 16 : ℝ) (4 / 9), f t ∈ Set.Icc (29 / 64 : ℝ) (15 / 32) := by
    simpa only [show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num, show (4 / 5 : ℝ) / (1 + 4 / 5) = 4 / 9 by norm_num,
      show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num, show (15 / 16 : ℝ) / 2 = 15 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLR
  -- Exclude all outside (5/12, 3/7)
  constructor
  · by_contra hle; push Not at hle
    by_cases h1 : x ≤ 1 / 4
    · exact absurd hfx (ne_of_lt (OMA.P_oeis_a048820_R1_H2.minkSmall hf x hx.1 h1))
    · by_cases h2 : x ≤ 2 / 7
      · exact OMA.P_oeis_a048820_R1_H2.band_le b1 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 1 / 3
        · exact OMA.P_oeis_a048820_R1_H2.band_le b2 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · by_cases h4 : x ≤ 3 / 8
          · exact OMA.P_oeis_a048820_R1_H2.band_le b3 (by norm_num) x ⟨by linarith, h4⟩ hfx
          · by_cases h5 : x ≤ 5 / 13
            · exact OMA.P_oeis_a048820_R1_H2.band_le b4 (by norm_num) x ⟨by linarith, h5⟩ hfx
            · by_cases h6 : x ≤ 2 / 5
              · exact OMA.P_oeis_a048820_R1_H2.band_le b5 (by norm_num) x ⟨by linarith, h6⟩ hfx
              · by_cases h7 : x ≤ 7 / 17
                · exact OMA.P_oeis_a048820_R1_H2.band_le b6 (by norm_num) x ⟨by linarith, h7⟩ hfx
                · exact OMA.P_oeis_a048820_R1_H2.band_le b7 (by norm_num) x ⟨by linarith, hle⟩ hfx
  · by_contra hge; push Not at hge
    by_cases h1 : x ≤ 10 / 23
    · exact OMA.P_oeis_a048820_R1_H2.band_ge b8 (by norm_num) x ⟨hge, h1⟩ hfx
    · by_cases h2 : x ≤ 7 / 16
      · exact OMA.P_oeis_a048820_R1_H2.band_ge b9 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 4 / 9
        · exact OMA.P_oeis_a048820_R1_H2.band_ge b10 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · exact absurd hfx (ne_of_gt (OMA.P_oeis_a048820_R1_H2.minkHigh hf x (by linarith) hx.2))

-- LowerFixedBisection
open private OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem lower_seed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fixed:f x=x):x∈cell 16 27549:=by
  obtain ⟨s,hs,hx,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x half fixed) fixed
  obtain ⟨_,_,l,r⟩:=MinkowskiSeparation.Witnesses.precell hf hs hit
  change x=MinkowskiSeparation.Witnesses.pre s at hx
  rw [←hx] at l r
  apply mem_cell.mpr;norm_num [Located];exact ⟨l,r⟩
end MinkowskiSeparation.Bisection

-- FourfoldWidths
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl
end MinkowskiSeparation.Bisection.Fourfold

-- OneSidedBirthBound
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set
theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega
end MinkowskiSeparation.MixedGrowth

-- TangentContactBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology
theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]
end MinkowskiSeparation.MixedGrowth.Chords

-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
theorem vertex_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) (si:i ≤ 2^n) (sj:j ≤ 2^n):
    (5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
     2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1) ↔
    (5/12 < point n i ∧ point n j < 3/7 ∧ point n i < f (point n i) ∧ f (point n j) < point n j):=by
  rw [(mesh_value hf si).2,(mesh_value hf sj).2]
  have dp (v:ℕ):0 < ((vertex n v).2:ℝ):=by exact_mod_cast positive n v
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) (dp i),div_lt_div_iff₀ (dp j) (by norm_num : (0:ℝ)<7),
    div_lt_div_iff₀ (dp i) (by positivity : 0 < (2:ℝ)^n),div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (dp j)]
  norm_cast
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by simpa only [Nat.mul_comm] using a,by simpa only [Nat.mul_comm] using b,by simpa only [Nat.mul_comm] using c,by simpa only [Nat.mul_comm] using d⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- NativeTwoContacts
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace TwoLowerContacts
open OMA.S_oeis_a048820 Set
open scoped Topology
theorem middle {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:0≤a) (b1:b≤1) (ab:a < b) (change_:(f a < a ∧ b < f b) ∨ (a < f a ∧ f b < b)):
    ∃ t∈Ioo a b,f t=t:=by
  let g:=fun z=>f z-z
  have sub_:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cont:ContinuousOn g (Icc a b):=(hf.1.mono sub_).sub continuousOn_id
  have ex:∃ z∈Icc a b,g z=0:=by
    rcases change_ with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc ab.le cont (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr r.le⟩)
    · exact intermediate_value_Icc' ab.le cont (show (0:ℝ)∈Icc (g b) (g a) from ⟨sub_nonpos.mpr r.le,sub_nonneg.mpr l.le⟩)
  obtain ⟨t,ht,zero⟩:=ex
  have ft:f t=t:=sub_eq_zero.mp zero
  have la:a≠t:=by rintro rfl;rcases change_ with h|h <;> linarith [h.1]
  have rb:t≠b:=by rintro rfl;rcases change_ with h|h <;> linarith [h.2]
  exact ⟨t,⟨ht.1.lt_of_ne la,ht.2.lt_of_ne rb⟩,ft⟩
end TwoLowerContacts

-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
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
theorem deficit_area {M i a b c d:ℕ} (det:b*c=a*d+1)
    (left:M*a < i*b) (right:(i+1)*d < M*c):
    b*d+b+d ≤ M:=by
  have du:d*(M*a+1) ≤ d*(i*b):=Nat.mul_le_mul_left _ left
  have bv:b*((i+1)*d+1) ≤ b*(M*c):=Nat.mul_le_mul_left _ right
  have equal:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [du,bv,equal]
theorem reversed_edge_area {n i:ℕ} (rev:reversedEdge n i):
    let b:=(vertex n i).2
    let d:=(vertex n (i+1)).2
    b*d+b+d ≤ 2^n:=
  deficit_area (oriented n i rev.1) rev.2.2.2.1 rev.2.2.2.2
end MinkowskiSeparation.MixedGrowth.Chords

-- ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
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
        exact (not_le_of_gt (MinkowskiLocalSlopes.Mesh.Orbit.small_denom n i fit)) (Nat.le_of_dvd (positive (n+2) i) (cop.dvd_of_dvd_mul_left dvd))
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
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversalDescent
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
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
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset
instance (n i : ℕ) : Decidable (reversedEdge n i) := by unfold reversedEdge;infer_instance
def reversedChild (n i : ℕ) := if reversedEdge (n+1) (2*i) then 2*i else 2*i+1
theorem child_on_edge {n i : ℕ} (hi:reversedEdge n i) :
    reversedEdge (n+1) (reversedChild n i) := by
  unfold reversedChild
  split <;> rename_i h
  · exact h
  · exact (edge_children hi).1.resolve_left h
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedRunAncestors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth
def descent (n i:ℕ):ℕ→ℕ
  | 0=>i
  | k+1=>reversedChild (n+k) (descent n i k)
theorem descent_reversed {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) :
    reversedEdge (n+k) (descent n i k) := by
  induction k with
  | zero=>exact rev
  | succ k ih=>exact child_on_edge ih
end MinkowskiSeparation.MixedGrowth.Chords

-- DescendingFixedPoint
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def descentCell (n i k:ℕ): Set ℝ:=Bisection.cell (n+k) (descent n i k)
theorem descentCell_nested (n i k:ℕ):descentCell n i (k+1)⊆descentCell n i k := by
  intro z hz
  change z∈Bisection.cell (n+k) (descent n i k)
  rw [←Bisection.children]
  change z∈Bisection.cell ((n+k)+1) (reversedChild (n+k) (descent n i k)) at hz
  unfold reversedChild at hz;split at hz
  · exact Or.inl hz
  · exact Or.inr hz
theorem unique_descent_value (n i:ℕ) {x y:ℝ}
    (X:∀ k,x∈descentCell n i k) (Y:∀ k,y∈descentCell n i k):x=y:=by
  by_contra diff
  obtain ⟨k,high⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have ex:1 < (2:ℝ)^k*|x-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr diff))).mp high
  have big:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k≤n+k by omega)) (abs_nonneg (x-y))
  obtain ⟨L,R⟩:=Bisection.mem_cell.mp (X k)
  obtain ⟨L',R'⟩:=Bisection.mem_cell.mp (Y k)
  have cap:(2:ℝ)^(n+k)*|x-y|≤1:=by
    rw [←abs_of_nonneg (show 0≤(2:ℝ)^(n+k) by positivity),←abs_mul,abs_le]
    constructor <;> nlinarith only [L,R,L',R']
  linarith only [ex,big,cap]
theorem reversed_cell_images {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (inside:x∈Bisection.cell n i):
    x∈Ioo (point n i) (point n (i+1)) ∧ x∈Ioo (5/12:ℝ) (3/7) ∧ f x∈Bisection.cell n i := by
  obtain ⟨l,r,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨a,A⟩:=mesh_value hf rev.1.le
  obtain ⟨b,B⟩:=mesh_value hf rev.1
  change (i:ℝ)/2^n≤x ∧ x≤((i:ℝ)+1)/2^n at inside
  push_cast at B
  rw [←A,←B] at inside
  have X:=up.trans_le inside.1
  have Y:=inside.2.trans_lt dn
  have unit:x∈Icc (0:ℝ) 1:=⟨a.1.trans X.le,Y.le.trans b.2⟩
  have F:=Orbit.increasing hf a unit X.le
  have G:=Orbit.increasing hf unit b Y.le
  exact ⟨⟨X,Y⟩,⟨l.trans X,Y.trans r⟩,A ▸ F,B ▸ G⟩
theorem descending_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    ∃! x:ℝ,f x=x ∧ ∀ k,x∈descentCell n i k := by
  let I:=descentCell n i
  have occ (k:ℕ):(I k).Nonempty:=Set.nonempty_Icc.mpr (by
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^(n+k));linarith)
  obtain ⟨x,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I (descentCell_nested n i)
    occ isCompact_Icc (fun _=>isClosed_Icc)
  have X:=mem_iInter.mp h
  have Y (k:ℕ):f x∈I k:=(reversed_cell_images hf (descent_reversed rev k) (X k)).2.2
  exact ⟨x,⟨unique_descent_value n i Y X,X⟩,fun _ good=>unique_descent_value n i good.2 X⟩
theorem endpoint_toward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    {n i:ℕ} (rev:reversedEdge n i) (inside:x∈Bisection.cell n i):
    point n i < f (point n i) ∧ f (point n i) < x ∧ x < f (point n (i+1)) ∧ f (point n (i+1)) < point n (i+1) := by
  obtain ⟨_,_,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨g,seed,_⟩:=reversed_cell_images hf rev inside
  have xunit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have L:=Orbit.increasing hf (mesh_value hf rev.1.le).1 xunit g.1.le
  have R:=Orbit.increasing hf xunit (mesh_value hf rev.1).1 g.2.le
  rw [fixed] at L R
  have no (j:ℕ) (fit:j≤2^n):x≠f (point n j):=by
    rw [(mesh_value hf fit).2];exact Orbit.no_left_dyadic hf half fixed n j
  exact ⟨up,L.lt_of_ne (no i rev.1.le).symm,R.lt_of_ne (no (i+1) rev.1),dn⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- PeriodicLevelTest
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

-- EndpointDisplacementLaw
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem recover_point (p q a d t:ℝ) (qp:0<q) :
    (p*(1-t*d/q)+a*t)/(q*(1-t*d/q)+d*t)=p/q+t*(q*a-p*d)/q^2 := by
  have D:q*(1-t*d/q)+d*t=q:=by field_simp;ring
  rw [D];field_simp;ring
end MinkowskiSeparation.MixedGrowth

-- ExactOrientedCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection Set
theorem reciprocal_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ):
    f (1/((k:ℝ)+1))=1/(2:ℝ)^k:=by
  induction k with
  | zero=>simpa using hf.2.2.1
  | succ k ih=>
    have P:0<(k:ℝ)+1:=by positivity
    have I:1/((k:ℝ)+1)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one P).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])⟩
    have A:=hf.2.2.2.2 _ I
    rw [ih] at A
    have E:(1/((k:ℝ)+1))/(1+1/((k:ℝ)+1))=1/(((k+1:ℕ):ℝ)+1):=by push_cast;field_simp <;> ring
    rw [E] at A
    simpa only [pow_succ,div_div] using A
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

-- NeighborSecantBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump OMA.S_oeis_a048820 Bisection.Fourfold Set
def areaPair (n i:ℕ):ℕ:=den n i*den n (i+1)
def heightPair (n i:ℕ):ℕ:=max (den n i) (den n (i+1))
end MinkowskiSeparation.CenterGrowth

-- ReversePointwiseBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem located_index {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {n i:ℕ} (loc:Located n i x):indexAt x n=i:=by
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) hx.1.le)).mpr
  refine ⟨loc.1,lt_of_le_of_ne loc.2 ?_⟩
  intro E
  apply Orbit.no_left_dyadic hf hx fx n (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
  push_cast
  linarith only [E,mul_comm x ((2:ℝ)^n)]
end MinkowskiSeparation.CenterGrowth

-- BirthEndpointSecants
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem rowSix:∀j:Fin 64,0<j.val → 5*(j.val+1)*(vertex 6 j.val).2≤6*64*(vertex 6 j.val).1:=by decide +kernel
theorem unit_endpoint_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {v:ℝ} (hv:v∈Icc (0:ℝ) 1):
    f v≤(6/5)*v:=by
  by_cases small:v<1/3
  · have G:f v≤v:=by
      by_contra! up
      have Z:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.reciprocal_value hf 2
      norm_num at Z
      obtain ⟨t,I,F⟩:=TwoLowerContacts.middle hf hv.1 (by norm_num) small (Or.inr ⟨up,by linarith only [Z]⟩)
      have S:=mem_cell.mp (lower_seed hf (show t∈Ioo (0:ℝ) (1/2) from ⟨hv.1.trans_lt I.1,by linarith [I.2]⟩) F)
      norm_num [Located] at S
      linarith only [S.1,I.2]
    linarith only [G,hv.1]
  obtain ⟨i,fit,L,R,_,U⟩:=locate hf hv 6
  have nz:0 < i:=by
    by_contra! H
    have eq:i=0:=by omega
    rw [eq] at R
    have one:point 6 1=(1/7:ℝ):=by norm_num [point,vertex,MinkowskiLocalSlopes.Mesh.add]
    rw [one] at R;linarith
  have qpos:0<((vertex 6 i).2:ℝ):=by exact_mod_cast positive 6 i
  have G:5*((i:ℝ)+1)*(vertex 6 i).2≤6*64*(vertex 6 i).1:=by exact_mod_cast rowSix ⟨i,fit⟩ nz
  have V:((vertex 6 i).1:ℝ)≤v*(vertex 6 i).2:=(div_le_iff₀ qpos).mp L
  norm_num at U
  have A:=mul_le_mul_of_nonneg_right U qpos.le
  apply (mul_le_mul_iff_left₀ qpos).mp
  nlinarith only [A,G,V]
theorem refined_sum (a b:ℕ):
    2*(a+b)^2≤ max (2*(max a b)^2+5*(a*b)) (10*(a*b)):=by
  wlog H:a≤b generalizing a b
  · simpa only [Nat.add_comm b a,Nat.mul_comm b a,max_comm b a] using this b a (by omega)
  rw [max_eq_right H]
  by_cases large:2*a≤b
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [Nat.mul_le_mul_left a large]
  · apply le_trans _ (le_max_right _ _)
    nlinarith only [Nat.mul_le_mul_left b (show b≤2*a by omega),Nat.mul_le_mul_left a H]
theorem refined_height_child (n i:ℕ):2*heightPair (n+1) i^2≤
    max (2*heightPair n (i/2)^2+5*areaPair n (i/2)) (10*areaPair n (i/2)):=by
  rcases Nat.mod_two_eq_zero_or_one i with w|w
  · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
    simp only [heightPair,areaPair,Fourfold.den_even,Fourfold.den_mid,Nat.mul_div_cancel_left _ (by decide:0<2),max_eq_right (Nat.le_add_right _ _)]
    exact refined_sum _ _
  · obtain ⟨j,rfl⟩:∃j,i=2*j+1:=⟨i/2,by omega⟩
    rw [show (2*j+1)/2=j by omega]
    simp only [heightPair,areaPair,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Fourfold.den_mid,max_eq_left (Nat.le_add_left _ _)]
    exact refined_sum _ _
end MinkowskiSeparation.CenterGrowth

-- FullSiblingDisplacement
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem full_sibling_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i ≤ den n (i+1)) (rd:den n (i+2) ≤ den n (i+1))
    (x:ℝ) (near:(den n (i+1):ℝ)^2*|x-point n (i+1)| *
      (if point n (i+1)≤x then (den n (i+2):ℝ) else (den n i:ℝ))≤den n (i+1)) :
    let q:ℝ:=den n (i+1)
    let t:=q^2*|x-point n (i+1)|
    let neighbor:ℝ:=if point n (i+1)≤x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))|=f (t/(1-t*neighbor/q+t)) := by
  let q:ℝ:=den n (i+1)
  let p:ℝ:=(vertex n (i+1)).1
  let t:=q^2*|x-point n (i+1)|
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  have x0:point n (i+1)=p/q:=rfl
  have tp:0≤t:=mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have S:0<(2:ℝ)^n:=by positivity
  have mid:(2:ℝ)^n*f (point n (i+1))=(i+1:ℕ):=by
    rw [(mesh_value hf (by omega : i+1≤2^n)).2]
    field_simp
  by_cases dir:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    let a:ℝ:=(vertex n (i+2)).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_pos dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast rd
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d=1:=by
      have e:=oriented n (i+1) (by omega)
      change (den n (i+1):ℝ)*(↑(vertex n (i+2)).1)-↑(vertex n (i+1)).1*↑(den n (i+2))=1
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show _ from e.trans (Nat.add_comm _ _)))
    have back:Chart.frac (mesh n (i+1)) u t=x:=by
      change (p*(1-t*d/q)+a*t)/(q*(1-t*d/q)+d*t)=x
      rw [MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D,mul_one]
      dsimp only [t];rw [abs_of_nonneg (sub_nonneg.mpr dir),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n (i+1) (by omega) f hf u t U tp H
    change (2^n:ℕ)*f (Chart.frac (mesh n (i+1)) u t)=((i+1:ℕ):ℝ)+f (t/(u+t)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have v:f (point n (i+1))≤f x:=(le_of_mul_le_mul_left (by linarith only [C,mid,norm]) S)
    dsimp only;rw [if_pos dir,abs_of_nonneg (sub_nonneg.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid]
  · let d:ℝ:=den n i
    let a:ℝ:=(vertex n i).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_neg dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast ld
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d= -1:=by
      have e:=oriented n i (by omega)
      have E:(den n i:ℝ)*p=a*q+1:=by dsimp only [p,a,q,den];exact_mod_cast e
      linarith only [E]
    have back:Chart.frac (mesh n i) t u=x:=by
      change (a*t+p*(1-t*d/q))/(d*t+q*(1-t*d/q))=x
      rw [add_comm (a*t),add_comm (d*t),MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D]
      dsimp only [t];rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge dir)),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n i (by omega) f hf t u tp U (by linarith only [H] : 0<t+u)
    change (2^n:ℕ)*f (Chart.frac (mesh n i) t u)=(i:ℝ)+f (u/(t+u)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have sym:=hf.2.2.2.1 _ args
    have flip:1-t/(u+t)=u/(t+u):=by rw [add_comm t u];field_simp [(show 0<u+t from H).ne'];ring
    rw [flip] at sym
    rw [Nat.cast_add,Nat.cast_one] at mid
    have v:f x≤f (point n (i+1)):=(le_of_mul_le_mul_left (by linarith only [C,mid,norm,sym]) S)
    dsimp only;rw [if_neg dir,abs_of_nonpos (sub_nonpos.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid,sym]
end MinkowskiSeparation.MixedGrowth

-- SiblingShapeTable
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh
def caps:Array ℕ:=#[
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14815,14939,15063,15223,15414,15604,15795,
  16000,16224,16447,16671,16894,17118,17341,17565,17788,18012,18235,18459,
  18682,18906,19130,19367]
def rowData:Array (ℕ×ℕ):=#[
  (0,1),(1,10),(1,9),(2,17),(1,8),(3,23),(2,15),(3,22),(1,7),(4,27),(3,20),(5,33),
  (2,13),(5,32),(3,19),(4,25),(1,6),(5,29),(4,23),(7,40),(3,17),(8,45),(5,28),(7,39),
  (2,11),(7,38),(5,27),(8,43),(3,16),(7,37),(4,21),(5,26),(1,5),(6,29),(5,24),(9,43),
  (4,19),(11,52),(7,33),(10,47),(3,14),(11,51),(8,37),(13,60),(5,23),(12,55),(7,32),(9,41),
  (2,9),(9,40),(7,31),(12,53),(5,22),(13,57),(8,35),(11,48),(3,13),(10,43),(7,30),(11,47),
  (4,17),(9,38),(5,21),(6,25),(1,4),(7,27),(6,23),(11,42),(5,19),(14,53),(9,34),(13,49),
  (4,15),(15,56),(11,41),(18,67),(7,26),(17,63),(10,37),(13,48),(3,11),(14,51),(11,40),(19,69),
  (8,29),(21,76),(13,47),(18,65),(5,18),(17,61),(12,43),(19,68),(7,25),(16,57),(9,32),(11,39),
  (2,7),(11,38),(9,31),(16,55),(7,24),(19,65),(12,41),(17,58),(5,17),(18,61),(13,44),(21,71),
  (8,27),(19,64),(11,37),(14,47),(3,10),(13,43),(10,33),(17,56),(7,23),(18,59),(11,36),(15,49),
  (4,13),(13,42),(9,29),(14,45),(5,16),(11,35),(6,19),(7,22),(1,3),(8,23),(7,20),(13,37),
  (6,17),(17,48),(11,31),(16,45),(5,14),(19,53),(14,39),(23,64),(9,25),(22,61),(13,36),(17,47),
  (4,11),(19,52),(15,41),(26,71),(11,30),(29,79),(18,49),(25,68),(7,19),(24,65),(17,46),(27,73),
  (10,27),(23,62),(13,35),(16,43),(3,8),(17,45),(14,37),(25,66),(11,29),(30,79),(19,50),(27,71),
  (8,21),(29,76),(21,55),(34,89),(13,34),(31,81),(18,47),(23,60),(5,13),(22,57),(17,44),(29,75),
  (12,31),(31,80),(19,49),(26,67),(7,18),(23,59),(16,41),(25,64),(9,23),(20,51),(11,28),(13,33),
  (2,5),(13,32),(11,27),(20,49),(9,22),(25,61),(16,39),(23,56),(7,17),(26,63),(19,46),(31,75),
  (12,29),(29,70),(17,41),(22,53),(5,12),(23,55),(18,43),(31,74),(13,31),(34,81),(21,50),(29,69),
  (8,19),(27,64),(19,45),(30,71),(11,26),(25,59),(14,33),(17,40),(3,7),(16,37),(13,30),(23,53),
  (10,23),(27,62),(17,39),(24,55),(7,16),(25,57),(18,41),(29,66),(11,25),(26,59),(15,34),(19,43),
  (4,9),(17,38),(13,29),(22,49),(9,20),(23,51),(14,31),(19,42),(5,11),(16,35),(11,24),(17,37),
  (6,13),(13,28),(7,15),(8,17),(1,2),(9,17),(8,15),(15,28),(7,13),(20,37),(13,24),(19,35),
  (6,11),(23,42),(17,31),(28,51),(11,20),(27,49),(16,29),(21,38),(5,9),(24,43),(19,34),(33,59),
  (14,25),(37,66),(23,41),(32,57),(9,16),(31,55),(22,39),(35,62),(13,23),(30,53),(17,30),(21,37),
  (4,7),(23,40),(19,33),(34,59),(15,26),(41,71),(26,45),(37,64),(11,19),(40,69),(29,50),(47,81),
  (18,31),(43,74),(25,43),(32,55),(7,12),(31,53),(24,41),(41,70),(17,29),(44,75),(27,46),(37,63),
  (10,17),(33,56),(23,39),(36,61),(13,22),(29,49),(16,27),(19,32),(3,5),(20,33),(17,28),(31,51),
  (14,23),(39,64),(25,41),(36,59),(11,18),(41,67),(30,49),(49,80),(19,31),(46,75),(27,44),(35,57),
  (8,13),(37,60),(29,47),(50,81),(21,34),(55,89),(34,55),(47,76),(13,21),(44,71),(31,50),(49,79),
  (18,29),(41,66),(23,37),(28,45),(5,8),(27,43),(22,35),(39,62),(17,27),(46,73),(29,46),(41,65),
  (12,19),(43,68),(31,49),(50,79),(19,30),(45,71),(26,41),(33,52),(7,11),(30,47),(23,36),(39,61),
  (16,25),(41,64),(25,39),(34,53),(9,14),(29,45),(20,31),(31,48),(11,17),(24,37),(13,20),(15,23),
  (2,3),(15,22),(13,19),(24,35),(11,16),(31,45),(20,29),(29,42),(9,13),(34,49),(25,36),(41,59),
  (16,23),(39,56),(23,33),(30,43),(7,10),(33,47),(26,37),(45,64),(19,27),(50,71),(31,44),(43,61),
  (12,17),(41,58),(29,41),(46,65),(17,24),(39,55),(22,31),(27,38),(5,7),(28,39),(23,32),(41,57),
  (18,25),(49,68),(31,43),(44,61),(13,18),(47,65),(34,47),(55,76),(21,29),(50,69),(29,40),(37,51),
  (8,11),(35,48),(27,37),(46,63),(19,26),(49,67),(30,41),(41,56),(11,15),(36,49),(25,34),(39,53),
  (14,19),(31,42),(17,23),(20,27),(3,4),(19,25),(16,21),(29,38),(13,17),(36,47),(23,30),(33,43),
  (10,13),(37,48),(27,35),(44,57),(17,22),(41,53),(24,31),(31,40),(7,9),(32,41),(25,32),(43,55),
  (18,23),(47,60),(29,37),(40,51),(11,14),(37,47),(26,33),(41,52),(15,19),(34,43),(19,24),(23,29),
  (4,5),(21,26),(17,21),(30,37),(13,16),(35,43),(22,27),(31,38),(9,11),(32,39),(23,28),(37,45),
  (14,17),(33,40),(19,23),(24,29),(5,6),(21,25),(16,19),(27,32),(11,13),(28,33),(17,20),(23,27),
  (6,7),(19,22),(13,15),(20,23),(7,8),(15,17),(8,9),(9,10),(1,1)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem row_exact:∀j:Fin 513,rowData[j.val]! = vertex 9 j.val:=by decide +kernel
def checkRow (k:ℕ):Bool:=(List.range 512).all fun j=>
  let v:=rowData[j]!
  let u:=rowData[j+1]!
  decide (3*u.1≤u.2 ∨
    16384*(j+1)*(64*v.2+(k+1)*v.1)≤512*v.1*64*caps[k]!+16384*(j+1)*64*v.1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem row_checks:∀k:Fin 64,checkRow k.val=true:=by decide +kernel
theorem row_cap (k j:ℕ) (K:k<64) (J:j<512):
    3*(vertex 9 (j+1)).1≤(vertex 9 (j+1)).2 ∨
    16384*(j+1)*(64*(vertex 9 j).2+(k+1)*(vertex 9 j).1)≤
      512*(vertex 9 j).1*64*caps[k]!+16384*(j+1)*64*(vertex 9 j).1:=by
  have C:=row_checks ⟨k,K⟩
  rw [checkRow,List.all_eq_true] at C
  have H:=of_decide_eq_true (C j (List.mem_range.mpr J))
  change 3*rowData[j+1]!.1≤rowData[j+1]!.2 ∨ _ at H
  rw [row_exact ⟨j+1,by omega⟩,row_exact ⟨j,by omega⟩] at H
  exact H
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cap_min : ∀k:Fin 64,9*16384≤10*caps[k.val]!:=by decide +kernel
end MinkowskiSeparation.CenterGrowth.Sibling

-- SiblingShapeEnvelope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem small_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:ℝ} (lo:0  ≤  s) (hi:s ≤ 1/3):
    f s ≤ (9/10)*s:=by
  let u:=s/(1-s)
  have D:0<1-s:=by linarith
  have unit_:u∈Icc (0:ℝ) 1:=⟨div_nonneg lo D.le,(div_le_one D).mpr (by linarith)⟩
  have E:=hf.2.2.2.2 _ unit_
  have eq:u/(1+u)=s:=by dsimp only [u];field_simp [D.ne'];ring
  rw [eq] at E
  have L:=unit_endpoint_envelope hf unit_
  have B:f s*(1-s) ≤ (3/5)*s:=by
    apply (le_div_iff₀ D).mp
    rw [E]
    dsimp only [u] at L
    convert (div_le_div_of_nonneg_right L (by norm_num: (0:ℝ) ≤ 2)) using 1 <;> ring
  apply (mul_le_mul_iff_left₀ D).mp
  have M:=mul_nonneg lo (show 0 ≤ 1/3-s by linarith)
  nlinarith only [B,M]
theorem shape_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ) (K:k<64)
    {s θ:ℝ} (unit_:s∈Icc (0:ℝ) 1) (slope:0 ≤ θ) (upper:θ ≤ ((k:ℝ)+1)/64):
    f s*(1-(1-θ)*s) ≤ ((caps[k]!:ℝ)/16384)*s:=by
  have U:((k:ℝ)+1)/64 ≤ 1:=by
    have K':(k:ℝ) ≤ 63:=by exact_mod_cast (show k ≤ 63 by omega)
    linarith only [K']
  have norm:0 ≤ f s:=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) unit_ unit_.1
  have plus:0 ≤ 1-θ:=by linarith
  have damp:0 ≤ 1-(1-θ)*s:=by nlinarith only [mul_le_mul_of_nonneg_left unit_.2 plus,slope]
  have cap:9*16384 ≤ 10*(caps[k]!:ℝ):=by exact_mod_cast cap_min ⟨k,K⟩
  by_cases small:s ≤ 1/3
  · calc
      _  ≤  f s:=by nlinarith only [mul_nonneg norm (mul_nonneg plus unit_.1)]
      _  ≤  (9/10)*s:=small_endpoint hf unit_.1 small
      _  ≤  _:=mul_le_mul_of_nonneg_right (by linarith only [cap]) unit_.1
  obtain ⟨j,J,L,R,_,B⟩:=locate hf unit_ 9
  have D:0<((vertex 9 j).2:ℝ):=by exact_mod_cast positive 9 j
  have E:0<((vertex 9 (j+1)).2:ℝ):=by exact_mod_cast positive 9 (j+1)
  rcases row_cap k j K (by exact J) with H|H
  · have V:3*((vertex 9 (j+1)).1:ℝ) ≤ (vertex 9 (j+1)).2:=by exact_mod_cast H
    have P:point 9 (j+1) ≤ 1/3:=by apply (div_le_iff₀ E).mpr;linarith only [V]
    exact (small (R.trans P)).elim
  · let a:ℝ:=(vertex 9 j).1
    let b:ℝ:=(vertex 9 j).2
    let g:ℝ:=caps[k]!
    let u:ℝ:=((k:ℝ)+1)/64
    have G:16384*((j:ℝ)+1)*(64*b+((k:ℝ)+1)*a) ≤ 512*a*64*g+16384*((j:ℝ)+1)*64*a:=by
      dsimp only [a,b,g]
      exact_mod_cast H
    have bound:(((j:ℝ)+1)/512)*(1-(1-u)*(a/b)) ≤ (g/16384)*(a/b):=by
      dsimp only [u]
      field_simp [show b≠0 from D.ne']
      rw [div_le_div_iff_of_pos_right (show 0<b from D)]
      nlinarith only [G]
    have lower:a/b ≤ s:=L
    have w:0 ≤ 1-u:=by dsimp only [u];linarith only [U]
    have ord:(1-u)*(a/b) ≤ (1-θ)*s:=(mul_le_mul_of_nonneg_left lower w).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [u];linarith only [upper] : 1-u ≤ 1-θ) unit_.1)
    have B':f s ≤ ((j:ℝ)+1)/512:=by norm_num at B;linarith only [B]
    calc
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-θ)*s):=mul_le_mul_of_nonneg_right B' damp
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-u)*(a/b)):=mul_le_mul_of_nonneg_left (by linarith only [ord]) (by positivity)
      _  ≤  _:=bound.trans (mul_le_mul_of_nonneg_left lower (by dsimp [g];positivity))
end MinkowskiSeparation.CenterGrowth.Sibling

-- SiblingAreaCertificate
namespace MinkowskiSeparation.CenterGrowth.Sibling
structure Span where
  la:ℤ
  ua:ℤ
  lb:ℤ
  ub:ℤ
def Span.back (w:Span):Span:=
  ⟨max 0 (max (w.la-w.ub) (w.lb-w.ua)),max (w.ua-w.lb) (w.ub-w.la),min w.la w.lb,min w.ua w.ub⟩
def Span.weight (w:Span) (k:ℕ):ℤ:=max (5*2^k*w.la*w.lb) (2*2^k*(max w.la w.lb)^2)
def Span.history (w:Span) : ℕ→ℕ→ℤ
  | 0,k=>w.weight k
  | h+1,k=>max (w.weight k) (w.back.history h (k+1))
def initial (i:ℕ):Span:=⟨i,(i:ℤ)+1,4096-(i:ℤ)-1,4096-(i:ℤ)⟩
def budget (i:ℕ):ℤ:=max (5*4096*(4096-(i:ℤ)-1)) ((initial i).history 5 1)
def cost (i:ℕ):Bool:=decide (100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i)
def batch (j:ℕ):Bool:=(List.range 64).all (fun k=>cost (64*j+k))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem batches:∀j:Fin 64,batch j.val=true:=by decide +kernel
theorem cost_valid (i:ℕ) (I:i<4096):
    100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i:=by
  have C:=batches ⟨i/64,by omega⟩
  rw [batch,List.all_eq_true] at C
  have Y:=C (i%64) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [show 64*(i/64)+i%64=i by omega] at Y
  exact of_decide_eq_true Y
def Span.Holds (w:Span) (u v:ℝ):Prop:=
    0≤w.la ∧ 0≤w.lb ∧ (w.la:ℝ)≤u ∧ u≤w.ua ∧ (w.lb:ℝ)≤v ∧ v≤w.ub
theorem Span.back_holds {w:Span} {u v:ℝ} (H:w.Holds u v):
    w.back.Holds (|u-v|) (min u v):=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  dsimp only [Span.Holds,Span.back]
  push_cast
  refine ⟨le_max_left _ _,le_min a b,max_le (abs_nonneg _) (max_le ?_ ?_),?_,min_le_min l L,min_le_min r R⟩
  · exact (sub_le_sub l R).trans (le_abs_self _)
  · exact (sub_le_sub L r).trans (by simpa only [abs_sub_comm] using le_abs_self (v-u))
  · rw [abs_le]
    exact ⟨by linarith only [le_max_right ((w.ua:ℝ)-w.lb) ((w.ub:ℝ)-w.la),l,R],
       (sub_le_sub r L).trans (le_max_left _ _)⟩
theorem Span.weight_bound {w:Span} {u v B:ℝ} (H:w.Holds u v) (k:ℕ)
    (A:5*(2:ℝ)^k*u*v≤B) (D:2*(2:ℝ)^k*(max u v)^2≤B):((w.weight k:ℤ):ℝ)≤B:=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  have al:0≤(w.la:ℝ):=by exact_mod_cast a
  have bl:0≤(w.lb:ℝ):=by exact_mod_cast b
  dsimp only [Span.weight]
  push_cast
  apply max_le
  · have M:=mul_le_mul l L bl (al.trans l)
    nlinarith only [mul_le_mul_of_nonneg_left M (show 0≤5*(2:ℝ)^k by positivity),A]
  · have M:=max_le_max l L
    have Q:=mul_self_le_mul_self (al.trans (le_max_left _ _)) M
    nlinarith only [mul_le_mul_of_nonneg_left Q (show 0≤2*(2:ℝ)^k by positivity),D]
end MinkowskiSeparation.CenterGrowth.Sibling

-- DescendingSiblingSecant
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem right_anchor {x r y t z K:ℝ} (xy:x≤y) (yr:y≤r) (rt:r≤t) (yz:y≤z)
    (one:1≤K) (cap:|z-y|≤K*|t-r|):|z-x|≤K*|t-x|:=by
  rw [abs_of_nonneg (sub_nonneg.mpr yz),abs_of_nonneg (sub_nonneg.mpr rt)] at cap
  rw [abs_of_nonneg (sub_nonneg.mpr (xy.trans yz)),abs_of_nonneg (sub_nonneg.mpr (xy.trans (yr.trans rt)))]
  nlinarith only [cap,yr,mul_le_mul_of_nonneg_right one (sub_nonneg.mpr (xy.trans yr))]
end MinkowskiSeparation.CenterGrowth

-- DescendingThreeSlope
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
open MinkowskiLocalSlopes.Mesh.Blocks
theorem child_choice (n i:ℕ):reversedChild n i=2*i ∨ reversedChild n i=2*i+1:=by
  unfold reversedChild;split <;> simp
theorem height_on_descent {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    2*heightPair (n+k) (descent n i k)^2≤2*heightPair n i^2+5*2^(n+k):=by
  induction k with
  | zero=>simp only [Nat.add_zero,descent];omega
  | succ k ih=>
    let m:=n+k
    let j:=descent n i k
    let c:=reversedChild m j
    have parent:c/2=j:=by rcases child_choice m j with A|A <;> dsimp only [c] <;> rw [A] <;> omega
    have H:=refined_height_child m c
    rw [parent] at H
    have V:areaPair m j<2^m:=by
      have G:=reversed_edge_area (descent_reversed rev k)
      change (vertex m j).2*(vertex m (j+1)).2<2^m
      have p:=positive m j
      change (vertex m j).2*(vertex m (j+1)).2+(vertex m j).2+(vertex m (j+1)).2≤2^m at G
      omega
    change 2*heightPair (m+1) c^2≤2*heightPair n i^2+5*2^(m+1)
    change 2*heightPair m j^2≤2*heightPair n i^2+5*2^m at ih
    rw [pow_succ (2:ℕ) m];omega
end MinkowskiSeparation.CenterGrowth

-- SiblingAncestorHistory
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820
def Span.Covers (w:Span) (x y:ℝ):Prop:=w.Holds x y ∨ w.Holds y x
theorem Span.remove_left {w:Span} {x y:ℝ} (X:0 ≤ x) (Y:0 ≤ y) (H:w.Covers x (x+y)):
    w.back.Covers x y:=by
  have L:x ≤ x+y:=by linarith
  right
  rcases H with a|a
  · have G:=w.back_holds a
    rwa [abs_of_nonpos (sub_nonpos.mpr L),min_eq_left L,show -(x-(x+y))=y by ring] at G
  · have G:=w.back_holds a
    rwa [abs_of_nonneg (sub_nonneg.mpr L),min_eq_right L,show x+y-x=y by ring] at G
def pathCovers (w:Span) (c:ℝ) (n i k:ℕ):Prop:=
  w.Covers (c*(den (n+k) (descent n i k):ℝ)) (c*(den (n+k) (descent n i k+1):ℝ))
theorem previous_covers {w:Span} {c:ℝ} (C:0 ≤ c) {n i k:ℕ} (H:pathCovers w c n i (k+1)):
    pathCovers w.back c n i k:=by
  let m:=n+k
  let j:=descent n i k
  change w.Covers (c*(den (m+1) (reversedChild m j):ℝ)) (c*(den (m+1) (reversedChild m j+1):ℝ)) at H
  change w.back.Covers (c*(den m j:ℝ)) (c*(den m (j+1):ℝ))
  rcases MinkowskiSeparation.CenterGrowth.child_choice m j with E|E
  · rw [E,Fourfold.den_even,Fourfold.den_mid,Nat.cast_add,mul_add] at H
    exact w.remove_left (by positivity) (by positivity) H
  · rw [E,Fourfold.den_mid,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Nat.cast_add,mul_add,add_comm] at H
    exact (w.remove_left (by positivity) (by positivity) H.symm).symm
theorem one_budget {w:Span} {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (k p h:ℕ)
    (H:pathCovers w c n i k):
    ((w.weight p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  let m:=n+k
  let j:=descent n i k
  let a:ℝ:=den m j
  let b:ℝ:=den m (j+1)
  let T:ℝ:=c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2)
  have ar:a*b ≤ 2^m:=by
    have V:=reversed_edge_area (descent_reversed rev k)
    dsimp only at V
    dsimp only [a,b,m,j,den]
    exact_mod_cast (show (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2 ≤ 2^(n+k) by omega)
  have ht:2*(max a b)^2 ≤ 2*(heightPair n i:ℝ)^2+5*2^m:=by
    dsimp only [a,b,m,j]
    have V:=height_on_descent rev k
    dsimp only [heightPair] at V ⊢
    exact_mod_cast V
  have up:(2:ℝ)^p ≤ 2^(p+h):=pow_le_pow_right₀ (by norm_num) (by omega)
  have Q:5*(2:ℝ)^p*(c*a)*(c*b) ≤ T:=by
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ar (show 0 ≤ 5*(2:ℝ)^p*c^2 by positivity),
      (show 0 ≤ c^2*(2*2^(p+h)*(heightPair n i:ℝ)^2) by positivity)]
  have R:2*(2:ℝ)^p*(max (c*a) (c*b))^2 ≤ T:=by
    rw [←mul_max_of_nonneg _ _ C]
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^p*c^2 by positivity),
      mul_le_mul_of_nonneg_right up (show 0 ≤ 2*c^2*(heightPair n i:ℝ)^2 by positivity)]
  change w.Covers (c*a) (c*b) at H
  rcases H with F|F
  · exact w.weight_bound F p Q R
  · exact w.weight_bound F p (by linarith only [Q] <;> ring_nf at * <;> assumption) (by simpa only [max_comm (c*b)] using R)
theorem history_on_path {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (h k p:ℕ)
    (fit:h ≤ k) {w:Span} (H:pathCovers w c n i k):
    ((w.history h p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  induction h generalizing w k p with
  | zero=>exact one_budget C rev k p 0 H
  | succ h ih=>
    cases k with
    | zero=>omega
    | succ k=>
      simp only [Span.history,Int.cast_max,max_le_iff]
      refine ⟨one_budget C rev (k+1) p (h+1) H,?_⟩
      have G:=ih k (p+1) (by omega) (previous_covers C H)
      simpa only [show n+k+(p+1)=n+(k+1)+p by omega,show p+1+h=p+(h+1) by omega] using G
end MinkowskiSeparation.CenterGrowth.Sibling

-- CalibratedSiblingCost
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection
noncomputable def angle (q d:ℕ):ℕ:=⌊4096/(q:ℝ)*d⌋₊
theorem angle_bounds {q d:ℕ} (dq:d<q):angle q d<4096 ∧
    (angle q d:ℝ) ≤ 4096/(q:ℝ)*d ∧ 4096/(q:ℝ)*d<(angle q d:ℝ)+1:=by
  let c:ℝ:=4096/(q:ℝ)
  have hp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have A:(angle q d:ℝ) ≤ c*d:=Nat.floor_le (show 0 ≤ c*d by dsimp only [c];positivity)
  have B:c*d<(angle q d:ℝ)+1:=Nat.lt_floor_add_one _
  have D:(d:ℝ)<q:=by exact_mod_cast dq
  have T:c*d<4096:=by dsimp [c];rw [div_mul_eq_mul_div,div_lt_iff₀ hp];linarith only [D]
  exact ⟨by exact_mod_cast A.trans_lt T,A,B⟩
theorem angle_group {q d:ℕ} (dq:d<q):
    angle q d/64<64 ∧ (d:ℝ)/q ≤ ((angle q d/64:ℕ)+1:ℝ)/64:=by
  obtain ⟨J,_,U⟩:=angle_bounds dq
  have Q:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have B:(angle q d:ℝ)+1 ≤ 64*((angle q d/64:ℕ):ℝ)+64:=by
    exact_mod_cast (show angle q d+1 ≤ 64*(angle q d/64)+64 by omega)
  refine ⟨by omega,?_⟩
  have H:=U.trans_le B
  rw [div_mul_eq_mul_div,div_lt_iff₀ Q] at H
  rw [div_le_div_iff₀ Q (by norm_num)]
  nlinarith only [H]
theorem calibrated_cost {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) (late:5 ≤ k) (d e:ℕ)
    (D:0<d) (E:0<e)
    (names:(d=den (n+k) (descent n i k) ∧ e=den (n+k) (descent n i k+1)) ∨
           (e=den (n+k) (descent n i k) ∧ d=den (n+k) (descent n i k+1)))
    (area:(d+e)*e ≤ 2^(n+k+1)):
    let q:=d+e
    (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*2^(n+k+1)+51*(heightPair n i:ℝ)^2:=by
  let q:=d+e
  let j:=angle q d
  let c:ℝ:=4096/q
  let H:ℝ:=(heightPair n i:ℝ)^2
  let M:ℝ:=2^(n+k+1)
  have dq:d<q:=by dsimp only [q];omega
  obtain ⟨fit,L,U⟩:=angle_bounds dq
  have qp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have cp:0<c:=by dsimp [c];positivity
  have scale:c*q=4096:=div_mul_cancel₀ _ qp.ne'
  have sum:c*d+c*e=4096:=by rw [←mul_add,←Nat.cast_add];exact scale
  change (j:ℝ) ≤ c*d at L
  change c*d<(j:ℝ)+1 at U
  have pair:(initial j).Holds (c*d) (c*e):=by
    dsimp only [Span.Holds,initial]
    push_cast
    have J':(j:ℤ)<4096:=by exact_mod_cast fit
    refine ⟨by positivity,by omega,L,U.le,by linarith only [sum,U],by linarith only [sum,L]⟩
  have P:pathCovers (initial j) c n i k:=by
    rcases names with ⟨a,b⟩|⟨a,b⟩
    · unfold pathCovers;rw [←a,←b];exact Or.inl pair
    · unfold pathCovers;rw [←a,←b];exact Or.inr pair
  have P':(((initial j).history 5 1:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    simpa only [M,H,show (2:ℝ)*2^(1+5:ℕ)=128 by norm_num] using history_on_path cp.le rev 5 k 1 late P
  have ar:(q:ℝ)*e ≤ M:=by dsimp only [q,M];exact_mod_cast area
  have cap0:5*4096*(4096-(j:ℝ)-1) ≤ c^2*(5*M+128*H):=by
    have low:4096-(j:ℝ)-1 ≤ c*e:=by linarith only [sum,U]
    have W:=mul_le_mul_of_nonneg_left ar (sq_nonneg c)
    have sqH:0 ≤ H:=sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left low (by norm_num: (0:ℝ) ≤ 5*4096),W,
      mul_nonneg (sq_nonneg c) sqH,congrArg (fun z:ℝ=>z*(c*e)) scale]
  have cap:((budget j:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    dsimp only [budget];push_cast;exact max_le (by norm_num at cap0;exact cap0) P'
  have F:100*5*(4096:ℝ)^2*(caps[j/64]!:ℝ) ≤ 199*16384*(budget j:ℝ):=by exact_mod_cast cost_valid j fit
  have R:=mul_le_mul_of_nonneg_right (F.trans (mul_le_mul_of_nonneg_left cap (by norm_num))) (sq_nonneg (q:ℝ))
  have eq:c^2*(q:ℝ)^2=4096^2:=by rw [←mul_pow,scale]
  have A:199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*4096^2*(5*M+128*H):=by
    rw [show 199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*(c^2*(q:ℝ)^2)*(5*M+128*H) by ring,eq]
  rw [A] at R
  change (caps[j/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*M+51*H
  nlinarith only [R,show 0 ≤ H from sq_nonneg _]
end MinkowskiSeparation.CenterGrowth.Sibling

-- OrientedSiblingSlope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth OMA.S_oeis_a048820 Set
theorem spatial_radius {n i:ℕ} (fit:i+2 ≤ 2^n) {x:ℝ} (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:ℝ:=den n (i+1)
    let d:ℝ:=if point n (i+1) ≤ x then den n (i+2) else den n i
    q^2*|x-point n (i+1)| *d ≤ q:=by
  let q:ℝ:=den n (i+1)
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  by_cases side:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n (i+2)
    have W:=width n (i+1) (by omega)
    change point n (i+2)-point n (i+1)=1/(q*d) at W
    have T:x-point n (i+1) ≤ 1/(q*d):=by linarith only [W,R]
    have A:=(le_div_iff₀ (mul_pos qp dp)).mp T
    simp only [if_pos side,abs_of_nonneg (sub_nonneg.mpr side)]
    change q^2*(x-point n (i+1))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]
  · let d:ℝ:=den n i
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n i
    have W:=width n i (by omega)
    change point n (i+1)-point n i=1/(d*q) at W
    have T:point n (i+1)-x ≤ 1/(d*q):=by linarith only [W,L]
    have A:=(le_div_iff₀ (mul_pos dp qp)).mp T
    simp only [if_neg side,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge side))]
    change q^2* (-(x-point n (i+1)))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]
theorem full_shaped_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2 ≤ 2^n) (ld:den n i<den n (i+1)) (rd:den n (i+2)<den n (i+1))
    (x:ℝ) (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:=den n (i+1)
    let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))| ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*|x-point n (i+1)|:=by
  let q:=den n (i+1)
  let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
  let v:ℝ:=(q:ℝ)^2*|x-point n (i+1)|
  let θ:ℝ:=(d:ℝ)/q
  let Y:=1-v*(d:ℝ)/q+v
  have pos:0<(q:ℝ):=by exact_mod_cast positive n (i+1)
  have LT:d<q:=by dsimp only [d,q];split <;> assumption
  have u:0 ≤ v:=by dsimp [v];positivity
  have θpos:0 ≤ θ:=by dsimp [θ];positivity
  have θone:θ ≤ 1:=(div_le_one pos).mpr (by exact_mod_cast LT.le)
  have B:=spatial_radius fit L R
  have int_:v*(d:ℝ) ≤ q:=by
    simpa only [q,d,v,Nat.cast_ite] using B
  have eq:Y=1+(1-θ)*v:=by dsimp [Y,θ];ring
  have py:0<Y:=by rw [eq];nlinarith only [mul_nonneg (sub_nonneg.mpr θone) u]
  have arg:v/Y∈Icc (0:ℝ) 1:=⟨div_nonneg u py.le,(div_le_one py).mpr (by dsimp [Y];linarith only [(div_le_one pos).mpr int_])⟩
  obtain ⟨K,group⟩:=angle_group LT
  have shape:=shape_envelope hf (angle q d/64) K arg θpos group
  have cancel_:(1-(1-θ)*(v/Y))*Y=1:=by field_simp;linarith only [eq]
  have V:=mul_le_mul_of_nonneg_right shape py.le
  rw [mul_assoc,cancel_,mul_one,mul_assoc,div_mul_cancel₀ _ py.ne'] at V
  have E:=full_sibling_displacement hf fit ld.le rd.le x
  have img:(2:ℝ)^n*|f x-f (point n (i+1))|=f (v/Y):=by
    simpa only [q,d,v,Y,Nat.cast_ite] using E B
  change _ ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*_
  rw [img,mul_assoc]
  exact V
end MinkowskiSeparation.CenterGrowth.Sibling

-- CalibratedSiblingExit
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem calibrated_exit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x t:ℝ} (fx:f x=x)
    (unit_:t∈Icc (0:ℝ) 1) {n₀ i₀:ℕ} (start:reversedEdge n₀ i₀) (k:ℕ) (late:5 ≤ k)
    (hit:x∈descentCell n₀ i₀ (k+1)) (parent:f t∈descentCell n₀ i₀ k)
    (exit_:f t∉descentCell n₀ i₀ (k+1)) {K:ℝ} (one:1 ≤ K)
    (cost:(199/100)*(2:ℝ)^(n₀+k+1)+51*(heightPair n₀ i₀:ℝ)^2 ≤ K*2^(n₀+k+1)):
    |f t-x| ≤ K*|t-x|:=by
  let n:=n₀+k
  let j:=descent n₀ i₀ k
  let c:=reversedChild n j
  have rev:reversedEdge (n+1) c:=descent_reversed start (k+1)
  have fit:j<2^n:=(descent_reversed start k).1
  have child:c=2*j ∨ c=2*j+1:=MinkowskiSeparation.CenterGrowth.child_choice n j
  change x∈Bisection.cell (n+1) c at hit
  change f t∉Bisection.cell (n+1) c at exit_
  let r:=point (n+1) (2*j+1)
  let M:ℝ:=2^(n+1)
  have mp:0<M:=by dsimp [M];positivity
  obtain ⟨fit2,L,R⟩:=birth_neighbors (q:=den (n+1) (2*j+1)) fit rfl
  have bound:2*j+1 ≤ 2^(n+1):=by omega
  obtain ⟨ru,V⟩:=mesh_value hf bound
  have mid:M*f r=2*j+1:=by
    change M*f (point (n+1) (2*j+1))=_
    rw [V]
    push_cast
    dsimp only [M]
    field_simp
  obtain ⟨lo,hi⟩:=mem_cell.mp parent
  have A:2*(j:ℝ) ≤ M*f t:=by dsimp only [M];rw [pow_succ];nlinarith only [lo]
  have B:M*f t ≤ 2*(j:ℝ)+2:=by dsimp only [M];rw [pow_succ];nlinarith only [hi]
  let a:=den n j
  let b:=den n (j+1)
  have ap:0<a:=positive n j
  have bp:0<b:=positive n (j+1)
  have ld:den (n+1) (2*j)=a:=Fourfold.den_even n j
  have rd:den (n+1) (2*j+2)=b:=by rw [show 2*j+2=2*(j+1) by omega,Fourfold.den_even]
  have q:den (n+1) (2*j+1)=a+b:=Fourfold.den_mid n j
  have pleft:=mesh_value hf (show 2*j ≤ 2^(n+1) by omega)
  have pright:=mesh_value hf fit2
  have lbound:point (n+1) (2*j) ≤ t:=by
    apply ((LevelTest.mono_strict hf).le_iff_le pleft.1 unit_).mp
    rw [pleft.2]
    apply (div_le_iff₀ mp).mpr
    push_cast
    linarith only [A,mul_comm M (f t)]
  have rbound:t ≤ point (n+1) (2*j+2):=by
    apply ((LevelTest.mono_strict hf).le_iff_le unit_ pright.1).mp
    rw [pright.2]
    apply (le_div_iff₀ mp).mpr
    push_cast
    linarith only [B,mul_comm M (f t)]
  have image:=full_shaped_endpoint hf fit2 (by rw [ld,q];omega) (by rw [rd,q];omega) t lbound rbound
  have area:den (n+1) c*den (n+1) (c+1) ≤ 2^(n+1):=by
    have V:=reversed_edge_area rev
    dsimp only at V
    dsimp only [den]
    omega
  have transfer {d e:ℕ} (D:0<d) (E:0<e) (names:(d=a ∧ e=b) ∨ (e=a ∧ d=b)) (add_:a+b=d+e)
      (area':(d+e)*e ≤ 2^(n+1)) (dir:(if r ≤ t then b else a)=d):
      |f t-f r| ≤ K*|t-r|:=by
    have H:=calibrated_cost start k late d e D E names area'
    change M*|f t-f r| ≤ (caps[angle (den (n+1) (2*j+1)) (if r ≤ t then den (n+1) (2*j+2) else den (n+1) (2*j))/64]!:ℝ)/16384*(den (n+1) (2*j+1):ℝ)^2*|t-r| at image
    rw [ld,rd,q,dir,add_] at image
    apply (mul_le_mul_iff_right₀ mp).mp
    exact image.trans ((mul_le_mul_of_nonneg_right (H.trans cost) (abs_nonneg _)).trans_eq (by dsimp only [M,n];ring))
  obtain ⟨ll,ly,ry,rr⟩:=endpoint_toward hf fx rev hit
  rcases child with e|e
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f r<f t:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨A,by change M*f t ≤ _;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le]⟩
    have T:r<t:=(LevelTest.mono_strict hf).lt_iff_lt ru unit_ |>.mp Y
    have A':(b+a)*a ≤ 2^(n+1):=by rw [ld,q] at area;simpa only [Nat.add_comm b a,Nat.mul_comm (a+b)] using area
    exact MinkowskiSeparation.CenterGrowth.right_anchor ry.le rr.le T.le Y.le one (transfer bp ap (Or.inr ⟨rfl,rfl⟩) (Nat.add_comm ..) A' (if_pos T.le))
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f t<f r:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨by change _ ≤ M*f t;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le],by linarith only [B]⟩
    have T:t<r:=(LevelTest.mono_strict hf).lt_iff_lt unit_ ru |>.mp Y
    have A':(a+b)*b ≤ 2^(n+1):=by rw [q,rd] at area;exact area
    have cap:=transfer ap bp (Or.inl ⟨rfl,rfl⟩) rfl A' (if_neg (not_le.mpr T))
    have neg:=MinkowskiSeparation.CenterGrowth.right_anchor (x:= -x) (y:= -f r) (r:= -r) (t:= -t) (z:= -f t)
      (neg_le_neg ly.le) (neg_le_neg ll.le) (neg_le_neg T.le) (neg_le_neg Y.le) one (by simpa only [neg_sub_neg,abs_sub_comm (f r) (f t),abs_sub_comm r t] using cap)
    simpa only [neg_sub_neg,abs_sub_comm x (f t),abs_sub_comm x t] using neg
end MinkowskiSeparation.CenterGrowth.Sibling

-- SlopeTwoCriterion
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem reverse_calibrated_with_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃N:ℕ,∀m≥N,areaPair m (indexAt x m)<2^m) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf w
  have win: x∈Ioo (5/12:ℝ) (3/7):=(reversed_cell_images hf w (path 0)).2.1
  have unit_:x∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have area (m:ℕ) (hm:n ≤ m):areaPair m (indexAt x m)<2^m:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
    have w':=descent_reversed w k
    rw [located_index hf half fx (mem_cell.mp (path k))]
    have G:=reversed_edge_area w'
    dsimp only at G
    change (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2<2^(n+k)
    have p:=positive (n+k) (descent n i k)
    omega
  refine ⟨x,win,fx,⟨n,area⟩,?_⟩
  intro ε ep
  let init:ℝ:=(heightPair n i:ℝ)^2
  obtain ⟨K₀,large⟩:=pow_unbounded_of_one_lt (51*init/ε) (by norm_num : (1:ℝ)<2)
  let K:=K₀+5
  let j:=descent n i K
  let m:=n+K
  have V:=descent_reversed w K
  have E:=endpoint_toward hf fx V (path K)
  let e:=min (x-f (point m j)) (f (point m (j+1))-x)
  have epos:0<e:=lt_min (sub_pos.mpr E.2.1) (sub_pos.mpr E.2.2.1)
  obtain ⟨δ,dp,continuity⟩:=(Metric.continuousWithinAt_iff.mp (hf.1 x unit_)) e epos
  refine ⟨δ,dp,?_⟩
  intro t ut near_
  by_cases same:f t=x
  · rw [same,sub_self,abs_zero];positivity
  have d:|f t-x|<e:=by
    have h:=continuity ut (by simpa only [Real.dist_eq] using near_)
    simpa only [Real.dist_eq,fx] using h
  have inside:f t∈descentCell n i K:=by
    obtain ⟨l,u⟩:=abs_lt.mp d
    have L:f (point m j)≤f t:=by linarith only [l,min_le_left (x-f (point m j)) (f (point m (j+1))-x)]
    have R:f t≤f (point m (j+1)):=by linarith only [u,min_le_right (x-f (point m j)) (f (point m (j+1))-x)]
    rw [(mesh_value hf V.1.le).2] at L
    rw [(mesh_value hf V.1).2] at R
    push_cast at R
    exact ⟨L,R⟩
  have leaves:∃k:ℕ,f t∉descentCell n i (K+k):=by
    by_contra! all_
    have stays (k:ℕ):f t∈descentCell n i k:=(antitone_nat_of_succ_le (f:=descentCell n i) (descentCell_nested n i))
      (show k≤K+k by omega) (all_ k)
    exact same (unique_descent_value n i stays path)
  classical
  let h:=Nat.find leaves
  have bad:f t∉descentCell n i (K+h):=Nat.find_spec leaves
  have hz:0<h:=by
    by_contra! z
    have eq:h=0:=by omega
    exact bad (by simpa only [eq,Nat.add_zero] using inside)
  let k:=K+(h-1)
  have prev:f t∈descentCell n i k:=by
    have P:=Nat.find_min leaves (show h-1<h by omega)
    exact not_not.mp P
  have next:f t∉descentCell n i (k+1):=by
    rw [show k+1=K+h by dsimp only [k];omega]
    exact bad
  apply Sibling.calibrated_exit hf fx ut w k (by dsimp only [k,K];omega) (path (k+1)) prev next
    (by linarith only [ep] : 1≤199/100+ε)
  have V:=large.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show K₀≤n+k+1 by dsimp only [k,K];omega))
  have A:=(div_lt_iff₀ ep).mp V
  change (199/100)*(2:ℝ)^(n+k+1)+51*init≤(199/100+ε)*2^(n+k+1)
  nlinarith only [A]
end MinkowskiSeparation.CenterGrowth
namespace CoverRows
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ) : V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
def E (n i:ℕ):Prop:=i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
theorem eq_edge (n i:ℕ):E n i ↔ MinkowskiSeparation.MixedGrowth.Chords.reversedEdge n i:=by
  simp only [E,eq_row,MinkowskiSeparation.MixedGrowth.Chords.reversedEdge]
end CoverRows
open MinkowskiSeparation.MixedGrowth.Chords MinkowskiSeparation.CenterGrowth
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1.H2 := by
  intro f hf rev
  change ∃n i:ℕ,CoverRows.E n i at rev
  simp only [CoverRows.eq_edge] at rev
  obtain ⟨x,S,F,⟨N,A⟩,caps⟩:=reverse_calibrated_with_area hf (integer_row_adjacent.mpr rev)
  obtain ⟨δ,dp,H⟩:=caps (1/100) (by norm_num)
  refine ⟨x,S,F,⟨N,?_⟩,δ,dp,?_⟩
  · intro m ge
    change (CoverRows.V m _).2*(CoverRows.V m _).2<_
    simp only [CoverRows.eq_row]
    exact A m ge
  · simpa only [show (199/100:ℝ)+1/100=2 by norm_num] using H
