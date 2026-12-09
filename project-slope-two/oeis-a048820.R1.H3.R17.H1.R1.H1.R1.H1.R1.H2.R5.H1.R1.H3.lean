import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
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
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
end MinkowskiSeparation
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection.FanDecision
end MinkowskiSeparation.Bisection.FanDecision
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Chart
end MinkowskiSeparation.Chart
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Pair
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.TraceBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.TraceBracket
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
end MinkowskiSeparation.MixedGrowth.Chords.Swap
namespace MinkowskiSeparation.ReturnGap
end MinkowskiSeparation.ReturnGap
namespace MinkowskiSeparation.Shadow
end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.Swaps
end MinkowskiSeparation.Swaps
namespace MinkowskiSeparation.Swaps.Distortion
end MinkowskiSeparation.Swaps.Distortion
namespace MinkowskiSeparation.Witnesses
end MinkowskiSeparation.Witnesses
namespace TwoLowerContacts
end TwoLowerContacts

section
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
end

section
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
end

section
-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh
end

section
-- RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820
noncomputable def indexAt (y : ℝ) (n : ℕ) : ℕ := ⌊(2:ℝ)^n*y⌋₊
end MinkowskiLocalSlopes.Mesh.Blocks
end

section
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
end

section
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
end

section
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
end

section
-- RationalJumpWord
namespace MinkowskiSeparation.Jump
def Reach (s:Box) := ∃ n i:ℕ,i<2^n ∧ s=mesh n i
theorem root_reach : Reach root := ⟨0,0,by decide,rfl⟩
theorem left_reach {s} (h:Reach s) : Reach s.left := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i,by rw [pow_succ];omega,(mesh_left ..).symm⟩
theorem right_reach {s} (h:Reach s) : Reach s.right := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i+1,by rw [pow_succ];omega,(mesh_right ..).symm⟩
structure Word where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving DecidableEq
def Word.act (w:Word) (s:Box) : Box :=
  ⟨s.a*w.a+s.c*w.b,s.b*w.a+s.d*w.b,s.a*w.c+s.c*w.d,s.b*w.c+s.d*w.d,s.j*w.m+w.j,s.m*w.m⟩
def Word.merge (u w:Word) : Word :=
  ⟨u.a*w.a+u.c*w.b,u.b*w.a+u.d*w.b,u.a*w.c+u.c*w.d,u.b*w.c+u.d*w.d,u.j*w.m+w.j,u.m*w.m⟩
theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring
def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
end MinkowskiSeparation.Jump
end

section
-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
end MinkowskiSeparation.CenterGrowth
end

section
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
end

section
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
end

section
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
theorem reach_conjugacy {s:Box} (r:Jump.Reach s) : ChartLaw s := by
  obtain ⟨n,i,hi,rfl⟩:=r
  exact mesh_conjugacy n i hi
end MinkowskiSeparation.Chart
end

section
-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
end MinkowskiSeparation.Bisection
end

section
-- OrbitBracket
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set Filter OMA.S_oeis_a048820
open scoped Topology
theorem endpoint_signs {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    f (5/12)<5/12 ∧ 3/7<f (3/7) := by
  have lo:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have hi:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at lo
  rw [hf.2.2.1] at hi
  norm_num at lo hi
  constructor <;> linarith
theorem between {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0≤a) (hb : b≤1) (ab : a≤b) (left : f a≤a) (right : b≤f b) :
    ∃ t∈Icc a b, f t=t := by
  let g:=fun z=>f z-z
  have sub : Icc a b ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨ha.trans h.1,h.2.trans hb⟩
  have each : ContinuousOn g (Icc a b):=(hf.1.mono sub).sub continuousOn_id
  obtain ⟨z,hz,eq⟩:=intermediate_value_Icc ab each (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr left,sub_nonneg.mpr right⟩)
  exact ⟨z,hz,sub_eq_zero.mp eq⟩
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- SignedBisection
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
theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩
theorem bracket_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) :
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
end

section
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
end

section
-- RationalShadow
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh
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
end

section
-- FareyHeightSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)
theorem one_gap {s:Box} {x:ℝ} {p q L:ℕ} (qp:0<q) (det:s.b*s.c=s.a*s.d+1)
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
end MinkowskiSeparation.Bisection
end

section
-- SignedHeightBound
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem product_large (n:ℕ):2^(16+n) ≤ (path n).b*(path n).d:=by
  obtain ⟨eq,hi⟩:=shape n
  let s:=path n
  have det:s.b*s.c=s.a*s.d+1:=by
    have e:=oriented (16+n) s.j hi
    simpa only [show mesh (16+n) s.j=s from eq.symm] using (show (mesh (16+n) s.j).b*(mesh (16+n) s.j).c=(mesh (16+n) s.j).a*(mesh (16+n) s.j).d+1 from e)
  have scale:s.m=2^(16+n):=congrArg Box.m eq
  obtain ⟨L,R⟩:=signs n
  change s.j*s.b ≤ s.m*s.a at L
  change s.m*s.c ≤ (s.j+1)*s.d at R
  rw [←scale]
  change s.m ≤ s.b*s.d
  nlinarith only [Nat.mul_le_mul_right s.d L,Nat.mul_le_mul_right s.b R,congrArg (s.m*·) det]
end MinkowskiSeparation.Bisection
end

section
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
end

section
-- NineAtFanWitness
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem three_lower_of_reversal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (la:5/12 < a) (ab:a < b) (ub:b < 3/7) (fa:a < f a) (fb:f b < b):
    ∃ x y z:ℝ,0 < x ∧ x < y ∧ y < z ∧ z < 1/2 ∧ f x=x ∧ f y=y ∧ f z=z:=by
  obtain ⟨fl,fr⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  obtain ⟨x,xs,fx⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num : (0:ℝ) ≤ 5/12) (by linarith : a ≤ 1) la.le fl.le fa.le
  obtain ⟨z,zs,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith : 0 ≤ b) (by norm_num : (3/7:ℝ) ≤ 1) ub.le fb.le fr.le
  have sub:Icc a b ⊆ Icc (0:ℝ) 1:=fun t h=>⟨by linarith [h.1],by linarith [h.2]⟩
  have cont:ContinuousOn (fun t=>f t-t) (Icc a b):=(hf.1.mono sub).sub continuousOn_id
  obtain ⟨y,ys,fy⟩:=intermediate_value_Icc' ab.le cont
    (show (0:ℝ)∈Icc (f b-b) (f a-a) from ⟨sub_nonpos.mpr fb.le,sub_nonneg.mpr fa.le⟩)
  have fix:f y=y:=sub_eq_zero.mp fy
  have xa:x < a:=lt_of_le_of_ne xs.2 (by rintro rfl;linarith)
  have bz:b < z:=lt_of_le_of_ne zs.1 (by rintro rfl;linarith)
  exact ⟨x,y,z,by linarith [xs.1],xa.trans_le ys.1,ys.2.trans_lt bz,by linarith [zs.2],fx,fix,fz⟩
end MinkowskiSeparation.Bisection.FanDecision
end

section
-- MixedFareyGrowth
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
end MinkowskiSeparation.MixedGrowth
end

section
-- DyadicMixing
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
theorem near_edge {y:ℝ} (yp:0≤y) (n:ℕ) (side:Bool):
    |y-(sideIndex (address y n) side:ℝ)/2^n| ≤ 1/(2:ℝ)^n:=by
  have pp:0<(2:ℝ)^n:=by positivity
  have abs_(u:ℝ):|u*2^n|=|u| *(2:ℝ)^n:=by rw [abs_mul,abs_of_pos pp]
  rw [←mul_le_mul_iff_of_pos_right pp,←abs_,div_mul_cancel₀ _ pp.ne',
    sub_mul,div_mul_cancel₀ _ pp.ne',abs_le]
  obtain ⟨l,r⟩:=cell_address yp n
  cases side <;> simp only [sideIndex,Bool.false_eq_true,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> linarith only [l,r]
def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth
end

section
-- QuestionImageHeight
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
end MinkowskiSeparation.MixedGrowth
end

section
-- RunLengthArea
namespace MinkowskiSeparation.MixedGrowth
def maxDen (s:ℕ→Bool) (n:ℕ):ℕ:=max (pair s n).1 (pair s n).2
theorem constant_pair (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    pair s (a+t)=let p:=pair s a
      if v then (p.1+t*p.2,p.2) else (p.1,p.2+t*p.1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq:=word t (by omega)
    have prev:=ih (fun j hj=>word j (by omega))
    rw [←Nat.add_assoc,pair.eq_2,eq,prev]
    cases v <;> simp [Nat.succ_mul] <;> omega
theorem maxDen_run (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    maxDen s (a+t)≤(t+1)*maxDen s a:=by
  let p:=pair s a
  let D:=maxDen s a
  have l:p.1≤D:=le_max_left ..;have r:p.2≤D:=le_max_right ..
  have lt_:=Nat.mul_le_mul_left t l;have rt:=Nat.mul_le_mul_left t r
  change max (pair s (a+t)).1 (pair s (a+t)).2 ≤ (t+1)*D
  rw [constant_pair s a t v word,Nat.succ_mul]
  cases v <;> simp only [Bool.false_eq_true,if_true,if_false] <;> apply max_le <;> dsimp only [p] at * <;> omega
end MinkowskiSeparation.MixedGrowth
end

section
-- SevenPointTangency
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection Bisection.FanDecision
theorem seed_bounds {x:ℝ} (hx:x∈Bisection.cell 16 27549):5/12<x ∧ x<3/7:=by
  obtain ⟨l,r⟩:=mem_cell.mp hx
  norm_num [CenterGrowth.Located] at l r
  constructor <;> linarith
end MinkowskiSeparation.MixedGrowth
end

section
-- TangentReflection
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
open scoped Topology
theorem nondyadic_reflect {x:ℝ} (xp:0≤x) (nd:Nondyadic x):Nondyadic (1-x):=by
  intro n j eq
  have P:0 < (2:ℝ)^n:=by positivity
  have id:=(eq_div_iff P.ne').mp eq
  have fit:j≤2^n:=by exact_mod_cast (by nlinarith only [id,mul_nonneg xp P.le] : (j:ℝ)≤2^n)
  apply nd n (2^n-j)
  rw [Nat.cast_sub fit,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff P.ne').mpr
  linarith only [id]
theorem reflected_maximum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (wide:x∈Icc (1/4:ℝ) (3/4)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    IsLocalMax (fun t=>f t-t) (1-x):=by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x≤f v-v}∈𝓝 x from valley)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min δ (1/4),lt_min dp (by norm_num),?_⟩
  intro y near
  rw [Real.dist_eq] at near
  have yb:|y-(1-x)| < 1/4:=near.trans_le (min_le_right ..)
  obtain ⟨lo,hi⟩:=abs_lt.mp yb
  have yu:1-y∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  have h:=ball (show 1-y∈Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,show 1-y-x= -(y-(1-x)) by ring,abs_neg]
    exact near.trans_le (min_le_left ..))
  change f x-x≤f (1-y)-(1-y) at h
  have H:=hf.2.2.2.1 (1-y) yu
  rw [show 1-(1-y)=y by ring] at H
  change f y-y≤f (1-x)-(1-x)
  rw [hf.2.2.2.1 x unit,fx]
  linarith only [h,H,fx]
end MinkowskiSeparation.MixedGrowth
end

section
-- FareyChordCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def weights : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then weights n (j/2) else add (weights n (j/2)) (weights n (j/2+1))
def combine (P Q w:Frac):Frac:=(w.1*P.1+w.2*Q.1,w.1*P.2+w.2*Q.2)
theorem vertex_coordinates (m i N j:ℕ) (fit:j≤2^N):vertex (m+N) (2^N*i+j)=
    combine (vertex m i) (vertex m (i+1)) (weights N j):=by
  induction N generalizing j with
  | zero=>
    have e:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp fit)
    rcases e with rfl|rfl <;> simp [weights,combine]
  | succ n ih=>
    let k:=j/2
    have lim:j≤2^n*2:=by simpa only [pow_succ] using fit
    have le:k≤2^n:=by dsimp [k];omega
    have adv:2^(n+1)*i=2*(2^n*i):=by ring
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have ix:j=2*k:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k) by omega,even_vertex,ih _ le]
      simp only [weights,if_pos even,k]
    · have ix:j=2*k+1:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k)+1 by omega,odd_vertex,
        show 2^n*i+k+1=2^n*i+(k+1) by omega,ih _ le,ih _ (by omega)]
      simp only [weights,if_neg (show j%2≠0 by omega),k,combine,add,Nat.add_mul]
      congr 1 <;> omega
def det (p q:Frac):ℤ:=(p.1:ℤ)*q.2-(p.2:ℤ)*q.1
theorem cross_displacement (P Q L R:Frac) (unit:P.2*Q.1=P.1*Q.2+1):
    ((combine P Q L).2:ℤ)*(combine P Q R).1-((combine P Q L).1:ℤ)*(combine P Q R).2=det L R:=by
  have eq:(P.2:ℤ)*Q.1=P.1*Q.2+1:=by exact_mod_cast unit
  simp only [combine,det,Nat.cast_add,Nat.cast_mul]
  linear_combination ((L.1:ℤ)*R.2-L.2*R.1)*eq
theorem point_coordinates {m i N l j:ℕ} (fit:i < 2^m) (hl:l≤2^N) (hj:j≤2^N):
    let U:=2^N*i; let a:=vertex (m+N) (U+l); let b:=vertex (m+N) (U+j)
    (point (m+N) (U+j)-point (m+N) (U+l))*(a.2*b.2:ℝ)=(det (weights N l) (weights N j):ℝ):=by
  dsimp only
  let a:=vertex (m+N) (2^N*i+l)
  let b:=vertex (m+N) (2^N*i+j)
  have ap:0 < (a.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+l)
  have bp:0 < (b.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+j)
  have h:=cross_displacement (vertex m i) (vertex m (i+1)) (weights N l) (weights N j) (oriented m i fit)
  rw [←vertex_coordinates _ _ _ _ hl,←vertex_coordinates _ _ _ _ hj] at h
  have hr:(a.2:ℝ)*b.1-(a.1:ℝ)*b.2=(det (weights N l) (weights N j):ℝ):=by exact_mod_cast h
  change ((b.1:ℝ)/b.2-(a.1:ℝ)/a.2)*(a.2*b.2)=_
  calc _=(a.2:ℝ)*b.1-(a.1:ℝ)*b.2:=by field_simp
       _ = _:=hr
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- FareySupportingChord
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def above (N l j k:ℕ):Prop:=
  let L:=weights N l; let J:=weights N j; let R:=weights N k
  let a:=((j:ℤ)+1-l)*det L R; let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧
    a*J.1 < b*R.1 ∧ a*J.2 ≤ b*R.2
instance (N l j k:ℕ):Decidable (above N l j k):=by unfold above;infer_instance
theorem chord_slope {m i N l j k:ℕ} (fit:i < 2^m) (check_:above N l j k):
    let P:=fun v=>point (m+N) (2^N*i+v)
    P l < P j ∧ P j < P k ∧ ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l):=by
  obtain ⟨lj,jk,limit,dl,dj,left_,right_⟩:=check_
  let U:=2^N*i
  let P:=fun v=>point (m+N) (U+v)
  let D:=fun v:ℕ=>((vertex (m+N) (U+v)).2:ℝ)
  let L:=weights N l;let J:=weights N j;let R:=weights N k
  let A:ℝ:=((j:ℝ)+1-l)*det L R;let B:ℝ:=((k:ℝ)-l)*det L J
  have leftR:A*J.1 < B*R.1:=by dsimp [A,B,L,J,R];exact_mod_cast left_
  have rightR:A*J.2≤B*R.2:=by dsimp [A,B,L,J,R];exact_mod_cast right_
  let p:=vertex m i;let q:=vertex m (i+1)
  have weights_ (v:ℕ) (hv:v≤2^N):D v=(weights N v).1*p.2+(weights N v).2*q.2:=by
    dsimp [D,U,p,q];rw [vertex_coordinates _ _ _ _ hv];simp [combine]
  have strict:A*D j < B*D k:=by
    rw [weights_ j (by omega),weights_ k limit]
    have g:=mul_lt_mul_of_pos_right leftR (show 0 < (p.2:ℝ) by exact_mod_cast positive m i)
    have h:=mul_le_mul_of_nonneg_right rightR (show 0≤(q.2:ℝ) by positivity)
    change A*(J.1*p.2+J.2*q.2) < B*(R.1*p.2+R.2*q.2)
    linarith only [g,h]
  have denpos (v:ℕ):0 < D v:=by dsimp [D];exact_mod_cast positive (m+N) (U+v)
  have w (a b:ℕ) (ha:a≤2^N) (hb:b≤2^N):
      (P b-P a)*(D a*D b)=(det (weights N a) (weights N b):ℝ):=point_coordinates fit ha hb
  have W:=w l j (by omega) (by omega)
  have V:=w l k (by omega) limit
  have E:=w j k (by omega) limit
  have grow {a b:ℕ} (h:0 < (P b-P a)*(D a*D b)):P a < P b:=
    sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos (denpos _) (denpos _))).mp h)
  refine ⟨grow (W ▸ (by exact_mod_cast dl)),grow (E ▸ (by exact_mod_cast dj)),?_⟩
  change ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l)
  change (((j:ℝ)+1-l)*_) *D j < (((k:ℝ)-l)*_)*D k at strict
  change _=(det L J:ℝ) at W;change _=(det L R:ℝ) at V
  rw [←V,←W] at strict
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos (denpos l) (denpos j)) (denpos k))).mp
  linarith only [strict]
theorem chord_excludes {a b c L J K M z:ℝ} (ab:a < b) (bc:b < c)
    (left_:z+L≤M*a) (right_:z+K≤M*c) (upper:M*b < z+J+1)
    (slope:(J+1-L)*(c-a) < (K-L)*(b-a)):False:=by
  have h:=mul_le_mul_of_nonneg_right left_ (sub_nonneg.mpr bc.le)
  have g:=mul_le_mul_of_nonneg_right right_ (sub_nonneg.mpr ab.le)
  have v:=mul_lt_mul_of_pos_right upper (sub_pos.mpr (ab.trans bc))
  linarith only [h,g,v,slope]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- TangentDigitBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0
theorem block_lt (s:ℕ→Bool) (m n:ℕ):block s m n < 2^n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [block,pow_succ];split <;> omega
theorem block_append (s:ℕ→Bool) (m n h:ℕ):
    block s m (n+h)=2^h*block s m n+block s (m+n) h:=by
  induction h with
  | zero=>simp [block]
  | succ h ih=>
    rw [←Nat.add_assoc,block,block.eq_2 s (m+n),ih,pow_succ,←Nat.add_assoc]
    ring
theorem block_address {x:ℝ} (xp:0≤x) (m n:ℕ):
    address x (m+n)=2^n*address x m+block (bit x) m n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [←Nat.add_assoc,address_succ xp,block,ih,pow_succ];ring
end MinkowskiSeparation.MixedGrowth.Chords
end

section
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
theorem fixed_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n;i < 2^n ∧ point n i≤x ∧ x≤point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf ⟨unit.1,unit.2.le⟩ (by rw [fx];exact unit.1) (by rwa [fx]) n
  rw [fx] at sz loc
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n)).2:ℝ))).mpr loc.1,
    (le_div_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n+1)).2:ℝ))).mpr loc.2⟩
theorem supporting_blocks {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,∀ N l k:ℕ,¬above N l (block (bit x) m N) k:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late N l k test
  let i:=address x m
  let U:=2^N*i
  let j:=block (bit x) m N
  let M:ℝ:=2^(m+N)
  let P:=fun v=>point (m+N) (U+v)
  obtain ⟨fit,A,B⟩:=fixed_cell hf unit fx nd m
  change i < 2^m at fit
  change point m i≤x at A;change x≤point m (i+1) at B
  have w:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have s:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ)≤ m:=by exact_mod_cast late
    nlinarith only [s,mul_le_mul_of_nonneg_right tm dp.le,dp])
  have UB:U+2^N≤2^(m+N):=by
    rw [pow_add,mul_comm (2^m)]
    dsimp [U];rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ fit
  have endpoints (v:ℕ) (sz:v≤2^N):(U:ℝ)+v≤M*P v:=by
    have left:=point_order (n:=m+N) (show U≤U+v by omega) (by omega)
    have right_:=point_order (n:=m+N) (show U+v≤U+2^N by omega) UB
    rw [show U+2^N=2^N*(i+1) by dsimp [U];ring,MinkowskiLocalSlopes.Mesh.Orbit.inherited] at right_
    change point (m+N) (2^N*i)≤P v at left
    rw [MinkowskiLocalSlopes.Mesh.Orbit.inherited] at left
    change P v≤point m (i+1) at right_
    have ev:=ball (show P v∈Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [A,B,left,right_,w,small])
    change f (P v)-P v≤f x-x at ev
    have fixedV:= (mesh_value hf (n:=m+N) (i:=U+v) (by omega)).2
    change f (P v)=((U+v:ℕ):ℝ)/M at fixedV
    rw [fx,fixedV] at ev
    have mp:0 < M:=by dsimp [M];positivity
    have z:((U+v:ℕ):ℝ)/M≤P v:=by linarith
    simpa only [Nat.cast_add,mul_comm] using (div_le_iff₀ mp).mp z
  have idx:address x (m+N)=U+j:=block_address unit.1 m N
  obtain ⟨_,F,_⟩:=fixed_cell hf unit fx nd (m+N)
  have dy:=(cell_address unit.1 (m+N)).2
  rw [idx] at F dy
  change P j≤x at F
  have u:M*P j < (U:ℝ)+j+1:=(mul_le_mul_of_nonneg_left F (show 0≤M by dsimp [M];positivity)).trans_lt
    (by simpa only [Nat.cast_add] using dy)
  obtain ⟨ab,bc,ch⟩:=chord_slope fit test
  exact chord_excludes ab bc (endpoints l (by exact test.1.le.trans (test.2.1.le.trans test.2.2.1)))
    (endpoints k test.2.2.1) u ch
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- TangentChordCertificates
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded0 : ∀ j:Fin 8,above 6 31 (32+j.val) 47:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded1 : ∀ j:Fin 16,above 7 0 (32+j.val) 59:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded2 : ∀ j:Fin 256,above 12 0 (1536+j.val) 1915:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded3 : ∀ j:Fin 16,above 11 1007 (1008+j.val) 1503:=by decide +kernel
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- MixedBadApproximation
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
theorem maxDen_grows {s:ℕ→Bool} (a t:ℕ):maxDen s (a+t)≤2^t*maxDen s a:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have step:=maxDen_run s (a+t) 1 (s (a+t)) (fun j hj=>by
      have eq:j=0:=by omega
      simp [eq])
    rw [←Nat.add_assoc,pow_succ]
    exact step.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))
theorem bounded_ratio {s:ℕ→Bool} {B:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (n:ℕ):
    maxDen s n≤2^B*height s n:=by
  by_cases nb:B≤n
  · let a:=n-B
    have eq:a+B=n:=Nat.sub_add_cancel nb
    have mx:=maxDen_grows (s:=s) a B
    have lo:=mixed_height (mix a)
    rw [eq] at mx lo
    exact mx.trans (Nat.mul_le_mul_left _ lo)
  · have mx:=maxDen_grows (s:=s) 0 n
    have one:height s 0=1:=rfl
    have lo:=height_mono s (Nat.zero_le n)
    rw [one] at lo
    simp only [Nat.zero_add,show maxDen s 0=1 by rfl,mul_one] at mx
    exact mx.trans ((Nat.pow_le_pow_right (by decide) (by omega : n≤B)).trans (Nat.le_mul_of_pos_right _ (by omega)))
theorem first_high_pair {s:ℕ→Bool} {B q:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (qp:0<q):
    ∃ n:ℕ,q<height s n ∧ maxDen s n≤(2*2^B)*q:=by
  have grow:=sum_growth s 0 (2*q)
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,mul_one] at grow
  have high:=mixed_height (mix (2*q))
  have ex:∃ n:ℕ,q<height s n:=⟨2*q+B,by omega⟩
  let n:=Nat.find ex
  have yes:q<height s n:=Nat.find_spec ex
  have no (lt_:n-1<n):height s (n-1)≤q:=le_of_not_gt (Nat.find_min ex lt_)
  have nz:n≠0:=by intro z;rw [z,show height s 0=1 by rfl] at yes;omega
  have back:n-1+1=n:=by omega
  have cap:=maxDen_grows (s:=s) (n-1) 1
  rw [back] at cap
  exact ⟨n,yes,cap.trans ((Nat.mul_le_mul_left 2 ((bounded_ratio mix (n-1)).trans
    (Nat.mul_le_mul_left _ (no (by omega))))).trans_eq (by ring))⟩
theorem graph_gap_of_mixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) {B:ℕ} (mix:∀ a:ℕ,Mixed (bit (f x)) a (a+B))
    (p q:ℕ) (qp:0<q):1≤((2*2^B:ℕ):ℝ)*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  obtain ⟨n,high,cap⟩:=first_high_pair mix qp
  obtain ⟨sz,loc⟩:=located_address hf dom unit.1 nd n
  unfold height at high
  unfold maxDen at cap
  rw [pair_address unit.1 unit.2] at high cap
  have gap:=MinkowskiSeparation.Bisection.one_gap (p:=p) qp (oriented n _ sz) high (le_max_left _ _ |>.trans cap) (le_max_right _ _ |>.trans cap) loc
  push_cast at gap ⊢
  convert gap using 1 <;> ring
end MinkowskiSeparation.MixedGrowth
end

section
-- SevenPointBadApproximation
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
def BadlyApproximable (x:ℝ):Prop:=∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q →
  c≤(q:ℝ)^2*|x-(p:ℝ)/q|
end MinkowskiSeparation.MixedGrowth
end

section
-- TangentForbiddenWords
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def contactWords (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,
    block s m 3≠4 ∧ block s m 3≠2 ∧ block s m 4≠6 ∧ block s m 7≠63
theorem exclude_short {s:ℕ→Bool} {m k h q l r:ℕ}
    (cert:∀ a:Fin (2^h),above (k+h) l (2^h*q+a.val) r)
    (free_:∀ N l r:ℕ,¬above N l (block s m N) r):block s m k≠q:=by
  intro eq
  have chosen:=cert ⟨block s (m+k) h,block_lt ..⟩
  apply free_ (k+h) l r
  simpa only [block_append,eq] using chosen
theorem max_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    contactWords (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,fun m late=>?_⟩
  have free_:=all_ m late
  exact ⟨exclude_short (h:=3) excluded0 free_,exclude_short (h:=4) excluded1 free_,
    exclude_short (h:=8) excluded2 free_,exclude_short (h:=4) excluded3 free_⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ContactZeroSpacing
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def recurrentDigits (s:ℕ→Bool):Prop:=∀ n:ℕ,∀ v:Bool,∃ j≥n,s j=v
def zeroSpacing (s:ℕ→Bool) (low high:ℕ):Prop:=∃ T:ℕ,∀ m≥T,s m=false →
    ∃ d:ℕ,low≤d ∧ d≤high ∧ s (m+d)=false ∧ ∀ j:ℕ,0 < j → j < d → s (m+j)=true
theorem oriented_spacing {s:ℕ→Bool} (contact:contactWords s) (recur:recurrentDigits s):zeroSpacing s 4 6:=by
  obtain ⟨T,free_⟩:=contact
  obtain ⟨M,mt,bit_⟩:=recur T true
  have isolated (m:ℕ) (late:M≤ m):s m=false → s (m+1)=true:=by
    induction m,late using Nat.le_induction with
    | base=>simp [bit_]
    | succ j late ih=>
      intro zero
      have prev:s j=true:=by cases eq:s j <;> simp_all
      cases next:s (j+1+1)
      · exfalso;apply (free_ j (by omega)).1
        simp [block,prev,zero,next]
      · rfl
  refine ⟨M,?_⟩
  intro m late zero
  obtain ⟨_,no010,no0110,no6⟩:=free_ m (by omega)
  have one:s (m+1)=true:=isolated m late zero
  have two:s (m+2)=true:=by
    cases eq:s (m+2)
    · exfalso;apply no010;simp [block,zero,one,eq]
    · rfl
  have three:s (m+3)=true:=by
    cases eq:s (m+3)
    · exfalso;apply no0110;simp [block,zero,one,two,eq]
    · rfl
  cases four:s (m+4)
  · exact ⟨4,by decide,by decide,four,by intro j pos lim;interval_cases j <;> assumption⟩
  cases five:s (m+5)
  · exact ⟨5,by decide,by decide,five,by intro j pos lim;interval_cases j <;> assumption⟩
  cases six:s (m+6)
  · exact ⟨6,by decide,by decide,six,by intro j pos lim;interval_cases j <;> assumption⟩
  · exfalso;apply no6;simp [block,zero,one,two,three,four,five,six]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- NondyadicRecurrence
namespace MinkowskiSeparation.MixedGrowth.Chords
theorem nondyadic_recurrent {x:ℝ} (xp:0≤x) (nd:Nondyadic x):recurrentDigits (bit x):=by
  intro a v
  by_contra! no
  let side:= !v
  have same (j:ℕ):bit x (a+j)=side:=by have h:=no (a+j) (by omega);cases v <;> cases e:bit x (a+j) <;> simp_all [side]
  let i:=sideIndex (address x a) side
  let gap:=|x-(i:ℝ)/2^a|
  have gp:0 < gap:=abs_pos.mpr (sub_ne_zero.mpr (nd a i))
  obtain ⟨t,grow⟩:=pow_unbounded_of_one_lt (1/gap) (by norm_num : (1:ℝ) < 2)
  have word:=constant_word xp side a t (fun j _=>same j)
  change sideIndex (address x (a+t)) side=2^t*i at word
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (a+t) side
  rw [word,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) a t] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel] at near
  have upper:gap≤1/(2:ℝ)^t:=near.trans (one_div_le_one_div_of_le (by positivity)
    (by have h:1≤(2:ℝ)^a:=one_le_pow₀ (by norm_num);nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^t by positivity)]))
  exact (not_lt_of_ge ((le_div_iff₀ (show (0:ℝ) < 2^t by positivity)).mp upper))
    (by simpa only [mul_comm] using (div_lt_iff₀ gp).mp grow)
theorem spacing_mix {s:ℕ→Bool} (space_:zeroSpacing s 4 6) (rec_:recurrentDigits s):
    ∃ B:ℕ,∀ m:ℕ,Mixed s m (m+B):=by
  obtain ⟨T,gaps⟩:=space_
  obtain ⟨Z,zt,first⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z≤ i ∧ i≤j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,first,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  have witness (a:ℕ) (large:Z≤a):Mixed s a (a+8):=by
    obtain ⟨i,zi,ia,iz,close⟩:=covered (a+5) (by omega)
    obtain ⟨d,dl,du,_,next⟩:=gaps i (by omega) iz
    intro v;cases v
    · exact ⟨i,by omega,by omega,iz⟩
    · exact ⟨i+1,by omega,by omega,next 1 (by decide) (by omega)⟩
  refine ⟨Z+8,?_⟩
  intro a v
  obtain ⟨j,low,hi,bit_⟩:=witness (max a Z) (le_max_right ..) v
  exact ⟨j,(le_max_left ..).trans low,by omega,bit_⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ContactBadApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
theorem graph_bad_of_mix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Ioo (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) {B:ℕ} (mix:∀ m:ℕ,Mixed (bit (f x)) m (m+B)):
    BadlyApproximable x:=by
  let C:ℝ:=(2*2^B:ℕ)
  have cp:0 < C:=by dsimp [C];positivity
  refine ⟨min (1/C) x,lt_min (by positivity) dom.1,?_⟩
  intro p q qp
  cases p with
  | ofNat k=>
    apply (min_le_left ..).trans
    apply (div_le_iff₀ cp).mpr
    have h:=graph_gap_of_mixed hf ⟨dom.1.le,dom.2.le⟩ unit nd mix k q qp
    change 1≤C*(q:ℝ)^2*|x-(k:ℝ)/q| at h
    change 1≤(q:ℝ)^2*|x-((k:ℤ):ℝ)/q| *C
    rw [Int.cast_natCast];linarith only [h]
  | negSucc k=>
    apply (min_le_right ..).trans
    have nz:((Int.negSucc k:ℤ):ℝ)≤0:=by rw [Int.cast_negSucc];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have dx:=div_nonpos_of_nonpos_of_nonneg nz (show (0:ℝ)≤q by positivity)
    have sep:x≤|x-((Int.negSucc k:ℤ):ℝ)/q|:=(show x≤x-((Int.negSucc k:ℤ):ℝ)/q by linarith only [dx]).trans (le_abs_self _)
    have one:1≤(q:ℝ):=by exact_mod_cast qp
    exact sep.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one))
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- BinaryRepeatApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection MinkowskiLocalSlopes.Mesh
theorem identical_blocks {x:ℝ} (xp:0≤x) {a b t:ℕ}
    (eq:block (bit x) a t=block (bit x) b t):
    |((2:ℝ)^b*x-address x b)-((2:ℝ)^a*x-address x a)| < 1/(2:ℝ)^t:=by
  let w:ℝ:=(block (bit x) b t:ℕ)
  have bounds (u:ℕ) (id:block (bit x) u t=block (bit x) b t):
      w≤(2:ℝ)^t*((2:ℝ)^u*x-address x u) ∧ (2:ℝ)^t*((2:ℝ)^u*x-address x u) < w+1:=by
    obtain ⟨L,R⟩:=cell_address xp (u+t)
    rw [block_address xp,id,pow_add] at L R
    push_cast at L R
    dsimp [w]
    constructor <;> linarith only [L,R]
  obtain ⟨A,B⟩:=bounds a eq
  obtain ⟨C,D⟩:=bounds b rfl
  rw [abs_lt]
  have P:0 < (2:ℝ)^t:=by positivity
  constructor
  · rw [neg_div',div_lt_iff₀ P]
    linarith only [B,C]
  · apply (lt_div_iff₀ P).mpr
    linarith only [A,D]
theorem repeating_rational {x:ℝ} (xp:0≤x) {a b t:ℕ} (ab:a < b)
    (eq:block (bit x) a t=block (bit x) b t):
    ∃ p:ℤ,∃ q:ℕ,0 < q ∧ q=2^b-2^a ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < (2:ℝ)^b/(2:ℝ)^t:=by
  let q:=2^b-2^a
  let p:ℤ:=(address x b:ℤ)-address x a
  have gt:(2:ℕ)^a < 2^b:=Nat.pow_lt_pow_right (by decide) ab
  have qp:0 < q:=Nat.sub_pos_of_lt gt
  have qt:(q:ℝ)=(2:ℝ)^b-2^a:=by dsimp only [q];rw [Nat.cast_sub gt.le];push_cast;rfl
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have pr:(p:ℝ)=(address x b:ℝ)-address x a:=by simp [p]
  have dif:=identical_blocks xp eq
  have R:|(q:ℝ)*x-p| < 1/(2:ℝ)^t:=by
    rw [qt,pr];convert dif using 2 <;> ring
  have Q:(q:ℝ)≤(2:ℝ)^b:=by rw [qt];linarith [show (0:ℝ)≤2^a by positivity]
  have Qx:|(q:ℝ)*x-p|=(q:ℝ)*|x-(p:ℝ)/q|:=by
    have factor:(q:ℝ)*x-p=q*(x-(p:ℝ)/q):=by field_simp
    rw [factor,abs_mul,abs_of_pos qr]
  rw [Qx] at R
  have bound:=mul_lt_mul_of_pos_left R qr
  have bound':=(mul_le_mul_of_nonneg_right Q (show (0:ℝ)≤1/(2:ℝ)^t by positivity))
  refine ⟨p,q,qp,rfl,?_⟩
  calc _=(q:ℝ)*(q*|x-(p:ℝ)/q|):=by ring
       _ < (2:ℝ)^b*(1/2^t):=bound.trans_le bound'
       _ = _:=by ring
theorem bounded_repeat_excess {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃ C:ℕ,∀ a b t:ℕ,a < b → block (bit x) a t=block (bit x) b t → t < b+C:=by
  obtain ⟨c,cp,all_⟩:=bad
  obtain ⟨C,large⟩:=pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ) < 2)
  refine ⟨C,?_⟩
  intro a b t ab eq
  obtain ⟨p,q,qp,_,h⟩:=repeating_rational xp ab eq
  have H:= (lt_div_iff₀ (show 0 < (2:ℝ)^t by positivity)).mp ((all_ p q qp).trans_lt h)
  by_contra! late
  have scale:(2:ℝ)^(b+C)≤2^t:=pow_le_pow_right₀ (by norm_num) late
  rw [pow_add] at scale
  have low:1 < (2:ℝ)^C*c:=(div_lt_iff₀ cp).mp large
  have h1:=mul_le_mul_of_nonneg_left scale cp.le
  have h2:=mul_lt_mul_of_pos_left low (show 0 < (2:ℝ)^b by positivity)
  linarith only [H,h1,h2]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
def reversedGraph (f:ℝ→ℝ):Prop:=∃ a b:ℝ,5/12 < a ∧ a < b ∧ b < 3/7 ∧ a < f a ∧ f b < b
theorem row_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {U:Set ℝ} (near:U∈𝓝 x):∃ N:ℕ,∀ n≥N,∃ i:ℕ,i < 2^n ∧ point n i∈U:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨N,hn⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n late
  obtain ⟨i,fit,L,R,_,_⟩:=locate hf unit n
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  have small:1/((n:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (N:ℝ)*δ:=(div_lt_iff₀ dp).mp hn
    have tm:(N:ℝ) ≤ n:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  refine ⟨i,fit,ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [L,R,width,small,dp]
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
theorem row_iff_graph {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):reversedRow ↔ reversedGraph f:=by
  constructor
  · rintro ⟨n,i,j,ij,sz,cert⟩
    obtain ⟨lo,hi,p,q⟩:=(vertex_comparison hf n i j (by omega) sz).mp cert
    have cmp:=point_order ij.le sz
    have neq:point n i≠point n j:=by rintro eq;rw [eq] at p;exact (not_lt_of_ge p.le) q
    exact ⟨_,_,lo,cmp.lt_of_ne neq,hi,p,q⟩
  · rintro ⟨a,b,al,ab,br,fa,fb⟩
    let c:=(a+b)/2
    have ac:a < c:=by dsimp [c];linarith
    have cb:c < b:=by dsimp [c];linarith
    have inside (t:ℝ) (l:5/12 < t) (r:t < 3/7):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have A:{t:ℝ | t∈Ioo (5/12) c ∧ t < f t}∈𝓝 a:=Filter.inter_mem (Ioo_mem_nhds al ac)
      (continuousAt_id.eventually_lt (inside a al (ab.trans br)) fa)
    have B:{t:ℝ | t∈Ioo c (3/7) ∧ f t < t}∈𝓝 b:=Filter.inter_mem (Ioo_mem_nhds cb br)
      ((inside b (al.trans ab) br).eventually_lt continuousAt_id fb)
    obtain ⟨N,lo⟩:=row_at hf (show a∈Icc (0:ℝ) 1 by constructor <;> linarith) A
    obtain ⟨M,hi⟩:=row_at hf (show b∈Icc (0:ℝ) 1 by constructor <;> linarith) B
    let n:=max N M
    obtain ⟨i,fi,⟨li,ic⟩,p⟩:=lo n (le_max_left ..)
    obtain ⟨j,fj,⟨cj,jr⟩,q⟩:=hi n (le_max_right ..)
    have ij:i < j:=by
      by_contra! order_
      exact (not_lt_of_ge (point_order order_ fi.le)) (ic.trans cj)
    exact ⟨n,i,j,ij,fj.le,(vertex_comparison hf n i j fi.le fj.le).mpr ⟨li,jr,p,q⟩⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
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
end

section
-- ContactOrReversal
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection
open scoped Topology
def lowerContact (f:ℝ→ℝ):Prop:=∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧
  (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)
def twoLower (f:ℝ→ℝ):Prop:=∃ a∈Ioo (5/12:ℝ) (3/7),∃ b∈Ioo (5/12:ℝ) (3/7),a < b ∧ f a=a ∧ f b=b
theorem contact_of_ordered_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (none:¬reversedRow)
    (two:twoLower f):lowerContact f:=by
  obtain ⟨a,wa,b,wb,ab,fa,fb⟩:=two
  let c:=(a+b)/2
  have ac:a < c:=by dsimp [c];linarith
  have cb:c < b:=by dsimp [c];linarith
  by_cases pos:∃ p∈Ioo (5/12:ℝ) c,p < f p
  · obtain ⟨p,wp,fp⟩:=pos
    refine ⟨b,wb,fb,Or.inr ?_⟩
    have near:Ioo c (3/7:ℝ)∈𝓝 b:=Ioo_mem_nhds cb wb.2
    filter_upwards [near] with t wt
    change f b-b ≤ f t-t
    rw [fb,sub_self];apply sub_nonneg.mpr
    exact le_of_not_gt (fun h=>none ((row_iff_graph hf).mpr ⟨p,t,wp.1,wp.2.trans wt.1,wt.2,fp,h⟩))
  · refine ⟨a,wa,fa,Or.inl ?_⟩
    have near:Ioo (5/12:ℝ) c∈𝓝 a:=Ioo_mem_nhds wa.1 ac
    filter_upwards [near] with t wt
    change f t-t ≤ f a-a
    rw [fa,sub_self];exact sub_nonpos.mpr (le_of_not_gt (fun h=>pos ⟨t,wt,h⟩))
theorem two_of_contact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (contact:lowerContact f):twoLower f:=by
  obtain ⟨x,wx,fx,up|down⟩:=contact
  · obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from up)
    let e:=min δ ((3/7:ℝ)-x)/2
    have ep:0 < e:=half_pos (lt_min dp (sub_pos.mpr wx.2))
    have d:e < δ:=by dsimp [e];linarith only [min_le_left δ ((3/7:ℝ)-x),dp]
    have h:x+e < 3/7:=by dsimp [e];linarith only [min_le_right δ ((3/7:ℝ)-x),wx.2]
    have near:x+e∈Metric.ball x δ:=by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ep] using d
    have y:=ball near
    change f (x+e)-(x+e) ≤ f x-x at y
    rw [fx,sub_self,sub_nonpos] at y
    rcases y.lt_or_eq with st|eq
    · have g:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
      rw [hf.2.2.1] at g;norm_num at g
      obtain ⟨b,bb,fb⟩:=TwoLowerContacts.middle hf (by linarith [wx.1]) (by norm_num) h (Or.inl ⟨st,by linarith only [g]⟩)
      exact ⟨x,wx,b,⟨by linarith [wx.1,bb.1],bb.2⟩,by linarith [bb.1],fx,fb⟩
    · exact ⟨x,wx,x+e,⟨by linarith [wx.1],h⟩,by linarith,fx,eq⟩
  · obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x ≤ f v-v}∈𝓝 x from down)
    let e:=min δ (x-(5/12:ℝ))/2
    have ep:0 < e:=half_pos (lt_min dp (sub_pos.mpr wx.1))
    have d:e < δ:=by dsimp [e];linarith only [min_le_left δ (x-(5/12:ℝ)),dp]
    have h:5/12 < x-e:=by dsimp [e];linarith only [min_le_right δ (x-(5/12:ℝ)),wx.1]
    have near:x-e∈Metric.ball x δ:=by rw [Metric.mem_ball,Real.dist_eq,show x-e-x= -e by ring,abs_neg,abs_of_pos ep];exact d
    have y:=ball near
    change f x-x ≤ f (x-e)-(x-e) at y
    rw [fx,sub_self,sub_nonneg] at y
    rcases y.lt_or_eq with st|eq
    · have g:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
      rw [hf.2.1] at g;norm_num at g
      obtain ⟨a,aa,fa⟩:=TwoLowerContacts.middle hf (by norm_num) (by linarith [wx.2]) h (Or.inl ⟨by linarith only [g],st⟩)
      exact ⟨a,⟨aa.1,by linarith [wx.2,aa.2]⟩,x,wx,by linarith [aa.2],fa,fx⟩
    · exact ⟨x-e,⟨h,by linarith [wx.2]⟩,x,wx,by linarith,eq.symm,fx⟩
theorem two_iff_contact_or_reversal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    twoLower f ↔ lowerContact f ∨ reversedRow:=by
  constructor
  · intro two;by_cases row:reversedRow
    · exact Or.inr row
    · exact Or.inl (contact_of_ordered_signs hf row two)
  · rintro (contact|row)
    · exact two_of_contact hf contact
    · obtain ⟨p,q,l,pq,r,fp,fq⟩:=(row_iff_graph hf).mp row
      obtain ⟨a,b,c,al,ab,bc,cr,fa,fb,fc⟩:=FanDecision.three_lower_of_reversal hf l pq r fp fq
      have wa:=MinkowskiSeparation.MixedGrowth.seed_bounds (lower_seed hf ⟨al,ab.trans (bc.trans cr)⟩ fa)
      have wb:=MinkowskiSeparation.MixedGrowth.seed_bounds (lower_seed hf ⟨al.trans ab,bc.trans cr⟩ fb)
      exact ⟨a,wa,b,wb,ab,fa,fb⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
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
end MinkowskiSeparation.MixedGrowth.Chords
end

section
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
end

section
-- ContactTangentSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def ordinate (f:ℝ→ℝ) (z:ℝ):ℝ:=f (z/(1+z))
noncomputable def weight (s:Box) (z:ℝ):ℝ:=s.b+s.d*z
noncomputable def ray (s:Box) (z:ℝ):ℝ:=Chart.frac s 1 z
theorem ray_difference {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:weight s r≠0) (hz:weight s z≠0):
    ray s r-ray s z=(r-z)/(weight s r*weight s z):=by
  have unit:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  simp only [ray,Chart.frac,mul_one,weight] at *
  rw [div_sub_div _ _ hr hz]
  congr 1
  linear_combination (r-z)*unit
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- FixedContactParameters
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology
noncomputable def param (s:Box) (x:ℝ):ℝ:=(s.b*x-s.a)/(s.c-s.d*x)
theorem param_at_point {s:Box} {x:ℝ} (bp:0 < s.b) (dp:0 < s.d)
    (l:(s.a:ℝ)/s.b < x) (r:x < (s.c:ℝ)/s.d):
    0 < param s x ∧ ray s (param s x)=x:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have L:0 < s.b*x-s.a:=by linarith only [(div_lt_iff₀ b).mp l]
  have R:0 < s.c-s.d*x:=by linarith only [(lt_div_iff₀ d).mp r]
  have pos:0 < param s x:=div_pos L R
  refine ⟨pos,?_⟩
  have e:(s.c-s.d*x)*param s x=s.b*x-s.a:=by
    rw [mul_comm,param,div_mul_cancel₀ _ R.ne']
  change (s.a*1+s.c*param s x)/(s.b*1+s.d*param s x)=x
  apply (div_eq_iff (by positivity : (s.b:ℝ)*1+s.d*param s x≠0)).mpr
  linarith only [e]
theorem ray_in_box {s:Box} (bp:0 < s.b) (dp:0 < s.d) (det:s.b*s.c=s.a*s.d+1)
    {r:ℝ} (rp:0 ≤ r): (s.a:ℝ)/s.b ≤ ray s r ∧ ray s r ≤ (s.c:ℝ)/s.d:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have w:0 < (s.b:ℝ)*1+s.d*r:=by positivity
  have delta:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  unfold ray Chart.frac
  constructor
  · apply (div_le_div_iff₀ b w).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (s.b:ℝ)*s.c-s.a*s.d by linarith) rp]
  · apply (div_le_div_iff₀ w d).mpr
    linarith only [delta]
theorem fixed_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨fit,L,R⟩:=fixed_cell hf unit fx nd n
  have avoid (j:ℕ) (size:j ≤ 2^n):point n j≠x:=by
    intro eq
    have v:=(mesh_value hf size).2
    rw [eq,fx] at v
    exact nd n j v
  exact ⟨fit,L.lt_of_ne (avoid _ fit.le),R.lt_of_ne (avoid _ (by omega)).symm⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- RotationConvergents
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
def err (α : ℝ) (q : ℕ) (p : ℤ) : ℝ := q*α-p
structure Pair (α : ℝ) where
  q : ℕ
  r : ℕ
  p : ℤ
  b : ℤ
  positive : 0 < q
  ascending : q < r
  unit : (q:ℤ)*b-(r:ℤ)*p=1 ∨ (q:ℤ)*b-(r:ℤ)*p= -1
  opposite : err α q p * err α r b < 0
  shrinking : |err α r b| < |err α q p|
  small : |err α q p| < 1
namespace Pair
variable {α : ℝ}
noncomputable def coefficient (v : Pair α) : ℕ := ⌊|err α v.q v.p|/|err α v.r v.b|⌋₊
theorem right_ne (v : Pair α) : err α v.r v.b ≠ 0 := by
  intro eq
  have h:=v.opposite
  rw [eq,mul_zero] at h
  exact lt_irrefl _ h
theorem coeff_pos (v : Pair α) : 1 ≤ v.coefficient := by
  unfold coefficient
  have h: (1:ℝ) ≤ |err α v.q v.p|/|err α v.r v.b| := (one_le_div (abs_pos.mpr v.right_ne)).mpr v.shrinking.le
  exact (Nat.le_floor (by simpa using h))
theorem error_combination (v : Pair α) (a : ℕ) :
    err α (v.q+a*v.r) (v.p+(a:ℤ)*v.b)=err α v.q v.p+a*err α v.r v.b := by
  unfold err
  push_cast
  ring
theorem residual (v : Pair α) :
    let a:=v.coefficient
    let x:=err α v.q v.p
    let y:=err α v.r v.b
    (|x+a*y|=|x|-(a:ℝ)*|y|) ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0 := by
  let a:=v.coefficient
  let x:=err α v.q v.p
  let y:=err α v.r v.b
  have yp:0 < |y|:=abs_pos.mpr v.right_ne
  have g:(a:ℝ) ≤ |x|/|y|:=Nat.floor_le (div_nonneg (abs_nonneg _) yp.le)
  have h:|x|/|y| < (a:ℝ)+1:=Nat.lt_floor_add_one _
  have lo:=(le_div_iff₀ yp).mp g
  have hi:=(div_lt_iff₀ yp).mp h
  change |x+a*y|=|x|-(a:ℝ)*|y| ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0
  rcases mul_neg_iff.mp v.opposite with ⟨xp,yn⟩|⟨xn,yp_⟩
  · change 0 < x at xp;change y < 0 at yn
    rw [abs_of_pos xp,abs_of_neg yn] at lo hi ⊢
    have s:0 ≤ x+a*y:=by linarith only [lo]
    rw [abs_of_nonneg s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonneg_of_nonpos s yn.le⟩
  · change x < 0 at xn;change 0 < y at yp_
    rw [abs_of_neg xn,abs_of_pos yp_] at lo hi ⊢
    have s:x+a*y ≤ 0:=by linarith only [lo]
    rw [abs_of_nonpos s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonpos_of_nonneg s yp_.le⟩
theorem nonzero_error (irr : Irrational α) {q : ℕ} (qp : 0 < q) (p : ℤ) :
    err α q p ≠ 0 := by
  intro zero
  apply irr.ne_rational p q
  rw [Int.cast_natCast]
  apply (eq_div_iff (by exact_mod_cast qp.ne' : (q:ℝ) ≠ 0)).mpr
  unfold err at zero
  linarith only [zero]
noncomputable def next (irr : Irrational α) (v : Pair α) : Pair α := by
  let a:=v.coefficient
  have ap:1 ≤ a:=v.coeff_pos
  have mul:v.r ≤ a*v.r:=by simpa only [one_mul] using Nat.mul_le_mul_right v.r ap
  have big:v.r < v.q+a*v.r:=by have t:=v.positive;omega
  refine ⟨v.r,v.q+a*v.r,v.b,v.p+(a:ℤ)*v.b,v.positive.trans v.ascending,big,?_,?_,?_,v.shrinking.trans v.small⟩
  · push_cast
    rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · rw [error_combination]
    have hp:=nonzero_error irr ((v.positive.trans v.ascending).trans big) (v.p+(a:ℤ)*v.b)
    rw [error_combination] at hp
    have le:=v.residual.2.2
    rw [mul_comm]
    exact lt_of_le_of_ne le (mul_ne_zero hp v.right_ne)
  · rw [error_combination]
    exact v.residual.2.1
end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- MechanicalDigitStrips
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
noncomputable def orbit (α β : ℝ) (i : ℕ) : ℝ := β+i*α
noncomputable def digit (α β : ℝ) (i : ℕ) : Bool := decide (⌊orbit α β (i+1)⌋=⌊orbit α β i⌋)
def hit (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) : Prop :=
    ⌊orbit α β i+err α q p⌋≠⌊orbit α β i⌋
theorem floor_shift (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) :
    ⌊orbit α β (i+q)⌋=⌊orbit α β i+err α q p⌋+p := by
  have eq:orbit α β (i+q)=(orbit α β i+err α q p)+p:=by
    unfold orbit err;push_cast;ring
  rw [eq,Int.floor_add_intCast]
theorem copy_block (α β : ℝ) (q : ℕ) (p : ℤ) (a L : ℕ)
    (free : ∀ i : ℕ, a ≤ i → i ≤ a+L → ¬hit α β q p i) :
    block (digit α β) a L=block (digit α β) (a+q) L := by
  classical
  induction L with
  | zero=>rfl
  | succ L ih=>
    have prev:=ih (fun i lo hi=>free i lo (by omega))
    have same (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+(L+1)) :
        ⌊orbit α β (i+q)⌋=⌊orbit α β i⌋+p := by
      have z:=free i lo hi
      unfold hit at z
      rw [floor_shift α β q p i,not_not.mp z]
    have l:=same (a+L) (by omega) (by omega)
    have r:=same (a+L+1) (by omega) (by omega)
    have bits:digit α β (a+q+L)=digit α β (a+L):=by
      unfold digit
      rw [show a+q+L+1=(a+L+1)+q by omega,show a+q+L=(a+L)+q by omega,r,l]
      simp
    rw [block.eq_2,block.eq_2,prev,bits]
theorem upper_strip {x e : ℝ} (ep : 0 < e) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, -e ≤ x-m ∧ x-m < 0 := by
  refine ⟨⌊x⌋+1,?_,?_⟩
  · push_cast
    by_contra! low
    apply hit_
    exact Int.floor_eq_iff.mpr ⟨by linarith only [Int.floor_le x,ep],by linarith only [low]⟩
  · push_cast;linarith only [Int.lt_floor_add_one x]
theorem lower_strip {x e : ℝ} (en : e < 0) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, 0 ≤ x-m ∧ x-m < -e := by
  refine ⟨⌊x⌋,sub_nonneg.mpr (Int.floor_le _),?_⟩
  by_contra! hi
  apply hit_
  exact Int.floor_eq_iff.mpr ⟨by linarith only [hi],by linarith only [Int.lt_floor_add_one x,en]⟩
theorem strip_difference {x y e : ℝ} (en : e≠0) (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+e⌋≠⌊y⌋) :
    ∃ m n : ℤ, |(x-m)-(y-n)| < |e| := by
  rcases lt_or_gt_of_ne en with neg|pos
  · obtain ⟨m,l,r⟩:=lower_strip neg hx
    obtain ⟨n,a,b⟩:=lower_strip neg hy
    refine ⟨m,n,?_⟩
    rw [abs_of_neg neg,abs_lt]
    constructor <;> linarith only [l,r,a,b]
  · obtain ⟨m,l,r⟩:=upper_strip pos hx
    obtain ⟨n,a,b⟩:=upper_strip pos hy
    refine ⟨m,n,?_⟩
    rw [abs_of_pos pos,abs_lt]
    constructor <;> linarith only [l,r,a,b]
theorem opposite_difference {x y e d : ℝ} (op : e*d < 0)
    (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+d⌋≠⌊y⌋) :
    ∃ m n : ℤ, (x-m)-(y-n)≠0 ∧ |(x-m)-(y-n)| < |e|+|d| := by
  rcases mul_neg_iff.mp op with ⟨ep,dn⟩|⟨en,dp⟩
  · obtain ⟨m,l,r⟩:=upper_strip ep hx
    obtain ⟨n,a,b⟩:=lower_strip dn hy
    have sign:(x-m)-(y-n) < 0:=by linarith only [r,a]
    refine ⟨m,n,sign.ne,?_⟩
    rw [abs_of_neg sign,abs_of_pos ep,abs_of_neg dn]
    linarith only [l,b]
  · obtain ⟨m,l,r⟩:=lower_strip en hx
    obtain ⟨n,a,b⟩:=upper_strip dp hy
    have sign:0 < (x-m)-(y-n):=by linarith only [l,b]
    refine ⟨m,n,sign.ne',?_⟩
    rw [abs_of_pos sign,abs_of_neg en,abs_of_pos dp]
    linarith only [r,a]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- RotationBestApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
variable {α : ℝ}
theorem coordinates (v : Pair α) (Q P : ℤ) :
    ∃ c d : ℤ, Q=c*v.q+d*v.r ∧ P=c*v.p+d*v.b := by
  let c:=Q*v.b-P*(v.r:ℤ)
  let d:=P*(v.q:ℤ)-Q*v.p
  rcases v.unit with h|h
  · refine ⟨c,d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination -Q*h
    · linear_combination -P*h
  · refine ⟨-c,-d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination Q*h
    · linear_combination P*h
theorem combination_signs {q r Q c d : ℤ} (qp : 0 < q) (rp : 0 < r)
    (lo : 0 < Q) (hi : Q < r) (eq : Q=c*q+d*r) :
    (1 ≤ c ∧ d ≤ 0) ∨ (c ≤ -1 ∧ 1 ≤ d) := by
  have not_large (h : 0 ≤ c) (k : 1 ≤ d) : False := by
    have a:=mul_nonneg h qp.le
    have b:=mul_le_mul_of_nonneg_right k rp.le
    linarith only [a,b,eq,hi]
  have not_small (h : c ≤ 0) (k : d ≤ 0) : False := by
    have a:=mul_nonpos_of_nonpos_of_nonneg h qp.le
    have b:=mul_nonpos_of_nonpos_of_nonneg k rp.le
    linarith only [a,b,eq,lo]
  by_cases h : 1 ≤ d
  · have neg : ¬0 ≤ c := fun hc=>not_large hc h
    exact Or.inr ⟨by omega,h⟩
  · have dn : d ≤ 0 := by omega
    have pos : ¬c ≤ 0 := fun hc=>not_small hc dn
    exact Or.inl ⟨by omega,dn⟩
theorem same_abs {v w : ℝ} (h : 0 ≤ v*w) : |v+w|=|v|+|w| := by
  rcases mul_nonneg_iff.mp h with ⟨vp,wp⟩|⟨vn,wn⟩
  · rw [abs_of_nonneg vp,abs_of_nonneg wp,abs_of_nonneg (add_nonneg vp wp)]
  · rw [abs_of_nonpos vn,abs_of_nonpos wn,abs_of_nonpos (add_nonpos vn wn)];ring
theorem best (v : Pair α) (Q P : ℤ) (lo : 0 < Q) (hi : Q < v.r) :
    |err α v.q v.p| ≤ |(Q:ℝ)*α-P| := by
  obtain ⟨c,d,hQ,hP⟩:=v.coordinates Q P
  obtain signs:=combination_signs (by exact_mod_cast v.positive) (by exact_mod_cast v.positive.trans v.ascending) lo hi hQ
  have cn : 1 ≤ |(c:ℝ)| := by
    rcases signs with ⟨h,_⟩|⟨h,_⟩
    · exact (by exact_mod_cast h : (1:ℝ) ≤ c).trans (le_abs_self _)
    · have g:(c:ℝ) ≤ -1:=by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [g])]
      linarith only [g]
  have cd : (c:ℝ)*d ≤ 0 := by
    rcases signs with ⟨h,k⟩|⟨h,k⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (by omega : 0 ≤ c)) (by exact_mod_cast k)
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : c ≤ 0)) (by exact_mod_cast (by omega : 0 ≤ d))
  have rep : (Q:ℝ)*α-P=(c:ℝ)*err α v.q v.p+(d:ℝ)*err α v.r v.b := by
    rw [hQ,hP];unfold err;push_cast;ring
  have aligned : 0 ≤ ((c:ℝ)*err α v.q v.p)*((d:ℝ)*err α v.r v.b) := by
    calc 0 ≤ ((c:ℝ)*d)*(err α v.q v.p*err α v.r v.b) := mul_nonneg_of_nonpos_of_nonpos cd v.opposite.le
         _ = _ := by ring
  rw [rep,same_abs aligned,abs_mul,abs_mul]
  have x:=mul_le_mul_of_nonneg_right cn (abs_nonneg (err α v.q v.p))
  have y:=mul_nonneg (abs_nonneg (d:ℝ)) (abs_nonneg (err α v.r v.b))
  linarith only [x,y]
theorem length_bound (v : Pair α) (irr : Irrational α) :
    |err α v.r v.b|+|err α (v.next irr).r (v.next irr).b| ≤ |err α v.q v.p| := by
  change |err α v.r v.b|+|err α (v.q+v.coefficient*v.r) (v.p+(v.coefficient:ℤ)*v.b)| ≤ _
  rw [error_combination,v.residual.1]
  have c:(1:ℝ) ≤ v.coefficient:=by exact_mod_cast v.coeff_pos
  have h:=mul_le_mul_of_nonneg_right c (abs_nonneg (err α v.r v.b))
  linarith only [h]
end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- SturmianRepeatSchedule
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
def repeatWithin (s:ℕ → Bool) (C N:ℕ):Prop:=
  ∃ a b t:ℕ, a < b ∧ b+t ≤ N ∧ b+C ≤ t ∧ block s a t=block s b t
theorem hit_bounds {s:ℕ → Bool} {C q q' N:ℕ} (qp:0 < q) (room:4*q+3*C+2 ≤ N)
    (no:¬repeatWithin s C N) (hit:ℕ → Prop)
    (copy:∀ a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit i) → block s a L=block s (a+q) L)
    (spaced:∀ i j:ℕ, i < j → hit i → hit j → i+q' ≤ j):
    ∃ t:ℕ, hit t ∧ t ≤ q+C ∧ q' ≤ t+q+C+2 := by
  classical
  have required (a:ℕ) (fits:2*(a+q)+C ≤ N):
      ∃ i:ℕ, a ≤ i ∧ i ≤ a+(a+q+C) ∧ hit i:=by
    by_contra! miss
    exact no ⟨a, a+q, a+q+C, by omega, by omega, le_rfl, copy _ _ miss⟩
  obtain ⟨t, _, upper, ht⟩:=required 0 (by omega)
  obtain ⟨v, after, cap, hv⟩:=required (t+1) (by omega)
  have d:=spaced t v (by omega) ht hv
  exact ⟨t, ht, by omega, by omega⟩
theorem schedule_repeat (s:ℕ → Bool) (q:ℕ → ℕ) (hit:ℕ → ℕ → Prop) (C:ℕ)
    (initial:q 0=1) (growth:∀ k:ℕ, q k < q (k+1))
    (law:∀ k:ℕ, q (k+2)=q (k+1)+q k ∨ 2*q (k+1)+q k ≤ q (k+2))
    (copy:∀ k a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit k i) → 
      block s a L=block s (a+q k) L)
    (same:∀ k i j:ℕ, i < j → hit k i → hit k j → i+q (k+1) ≤ j)
    (adjacent:∀ k i j:ℕ, hit (k+1) i → hit (k+2) j → 
      i+q (k+1) ≤ j ∨ j+q (k+1) ≤ i):repeatWithin s C (400*(C+3)) := by
  classical
  by_contra no
  let e:=C+3
  have qpos (k:ℕ):0 < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>exact ih.trans (growth k)
  have window (k:ℕ) (small:q k ≤ 70*e):
      ∃ t:ℕ, hit k t ∧ t ≤ q k+e ∧ q (k+1) ≤ t+q k+e:=by
    obtain ⟨t, v, l, r⟩:=hit_bounds (qpos k) (by dsimp[e] at small;omega) no (hit k)
      (copy k) (same k)
    exact ⟨t, v, by dsimp[e];omega, by dsimp[e];omega⟩
  have cap (k:ℕ) (small:q k ≤ 70*e):q (k+1) ≤ 2*q k+2*e:=by
    obtain ⟨_, _, l, r⟩:=window k small
    omega
  have grows (k:ℕ):k < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>have h:=growth k;omega
  have ex:∃ k:ℕ, 2*e < q k:=⟨2*e, grows _⟩
  let k:=Nat.find ex
  have high:2*e < q k:=Nat.find_spec ex
  have kn:k≠0:=by intro v;rw [v, initial] at high;dsimp[e] at high;omega
  obtain ⟨p, pe⟩:=Nat.exists_eq_succ_of_ne_zero kn
  have prev:q p ≤ 2*e:=by
    have h:=Nat.find_min ex (m:=p) (by change p < k;omega)
    omega
  have Q:q k ≤ 6*e:=by have h:=cap p (by omega);rw [pe];exact h.trans (by omega)
  have Q1:q (k+1) ≤ 14*e:=by have h:=cap k (by omega);omega
  have Q2:q (k+2) ≤ 30*e:=by exact (cap (k+1) (by omega)).trans (by omega)
  have Q3:q (k+3) ≤ 62*e:=by exact (cap (k+2) (by omega)).trans (by omega)
  obtain ⟨i, vi, iu, il⟩:=window (k+1) (by omega)
  obtain ⟨j, vj, ju, jl⟩:=window (k+2) (by omega)
  obtain ⟨l, vl, lu, ll⟩:=window (k+3) (by omega)
  have h1:=growth k
  have h2:=growth (k+1)
  have L0:=law k
  have L1:=law (k+1)
  have L2:=law (k+2)
  have O1:=adjacent k i j vi vj
  have O2:=adjacent (k+1) j l vj vl
  have cap2:=cap (k+2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at il jl ll h2 L1 L2 O2 cap2
  clear pe prev kn Q Q1 Q2 Q3
  omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- SturmianFiniteRepetition
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
theorem apart {α β : ℝ} (v : Pair α) {i j : ℕ} {m n : ℤ} (ij : i < j)
    (close : |(orbit α β j-n)-(orbit α β i-m)| < |err α v.q v.p|) :
    i+v.r ≤ j := by
  by_contra! short
  have a:=v.best ((j:ℤ)-i) (n-m) (by omega) (by omega)
  have eq:(((j:ℤ)-i:ℤ):ℝ)*α-((n-m:ℤ):ℝ)=(orbit α β j-n)-(orbit α β i-m):=by
    unfold orbit;push_cast;ring
  rw [eq] at a
  exact not_lt_of_ge a close
theorem equal_time {x : ℝ} {m n : ℤ} (ne : (x-m)-(x-n)≠0)
    (short : |(x-m)-(x-n)| < 1) : False := by
  have eq:(x-m)-(x-n)=((n-m:ℤ):ℝ):=by push_cast;ring
  rw [eq] at short ne
  have z: n-m≠0:=by exact_mod_cast ne
  have a:=abs_lt.mp short
  have l:(-1:ℤ) < n-m:=by exact_mod_cast a.1
  have h:n-m < 1:=by exact_mod_cast a.2
  omega
theorem same_times {α β : ℝ} (v : Pair α) (i j : ℕ) (ij : i < j)
    (hi : hit α β v.q v.p i) (hj : hit α β v.q v.p j) : i+v.r ≤ j := by
  have nz:err α v.q v.p ≠ 0:=fun h=>by have g:=v.opposite;rw [h,zero_mul] at g;exact lt_irrefl _ g
  obtain ⟨n,m,close⟩:=strip_difference nz hj hi
  exact apart v ij close
theorem neighboring_times {α β : ℝ} (irr : Irrational α) (v : Pair α) (i j : ℕ)
    (hi : hit α β v.r v.b i) (hj : hit α β (v.next irr).r (v.next irr).b j) :
    i+v.r ≤ j ∨ j+v.r ≤ i := by
  obtain ⟨m,n,ne,small⟩:=opposite_difference (v.next irr).opposite hi hj
  have close:=small.trans_le (v.length_bound irr)
  rcases lt_trichotomy i j with lt|eq|gt
  · left;apply apart (m:=m) (n:=n) v lt
    rwa [abs_sub_comm]
  · subst j
    exact False.elim (equal_time ne (close.trans v.small))
  · exact Or.inr (apart v gt close)
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- SturmianAllSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
noncomputable def startSmall {α : ℝ} (irr : Irrational α) (pos : 0 < α) (half : α < 1/2) : Pair α := by
  let a:=⌊1/α⌋₊
  have lower:(a:ℝ)*α ≤ 1:=(le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have upper:1 < ((a:ℝ)+1)*α:=(div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have big:2 ≤ a:=Nat.le_floor ((le_div_iff₀ pos).mpr (by norm_num;linarith only [half]))
  have strict:(a:ℝ)*α < 1:=lower.lt_of_ne (fun eq=>
    nonzero_error irr (by omega : 0 < a) 1 (by unfold err;push_cast;linarith only [eq]))
  refine ⟨1,a,0,1,by decide,by omega,?_,?_,?_,?_⟩
  · left;simp
  all_goals simp only [err,Nat.cast_one,Int.cast_zero,Int.cast_one,one_mul,sub_zero]
  · exact mul_neg_of_pos_of_neg pos (by linarith only [strict])
  · rw [abs_of_pos pos,abs_of_neg (by linarith only [strict])]
    linarith only [upper]
  · rw [abs_of_pos pos];linarith only [half]
noncomputable def reflect {α : ℝ} (v : Pair α) : Pair (1-α) := by
  have mirror (q : ℕ) (p : ℤ) : err (1-α) q ((q:ℤ)-p)= -err α q p:=by
    unfold err;push_cast;ring
  refine ⟨v.q,v.r,(v.q:ℤ)-v.p,(v.r:ℤ)-v.b,v.positive,v.ascending,?_,?_,?_,?_⟩
  · rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · simpa only [mirror,neg_mul_neg] using v.opposite
  · simpa only [mirror,abs_neg] using v.shrinking
  · simpa only [mirror,abs_neg] using v.small
theorem initial_pair {α : ℝ} (irr : Irrational α) (pos : 0 < α) (one : α < 1) :
    ∃ v : Pair α, v.q=1 := by
  rcases lt_trichotomy α (1/2) with small|equal|large
  · exact ⟨startSmall irr pos small,rfl⟩
  · exact False.elim (irr.ne_rational 1 2 (by norm_num;exact equal))
  · have other : Irrational (1-α):=by
      intro h
      obtain ⟨r,eq⟩:=h
      exact irr ⟨1-r,by push_cast;linarith only [eq]⟩
    let v:=startSmall other (sub_pos.mpr one) (by linarith only [large])
    have h:∃ w : Pair (1-(1-α)),w.q=1:=⟨reflect v,rfl⟩
    rwa [show 1-(1-α)=α by ring] at h
noncomputable def iterate {α : ℝ} (irr : Irrational α) (w : Pair α) : ℕ → Pair α
  | 0=>w
  | n+1=>(iterate irr w n).next irr
end Pair
/-- Every intercept and every irrational slope has a long repeated factor within the same finite horizon. -/
theorem all_slopes_repeat {α : ℝ} (irr : Irrational α) (lo : 0 < α) (hi : α < 1)
    (β : ℝ) (C : ℕ) : repeatWithin (digit α β) C (400*(C+3)) := by
  obtain ⟨base,unit⟩:=Pair.initial_pair irr lo hi
  let v:=Pair.iterate irr base
  refine schedule_repeat _ (fun k=>(v k).q) (fun k=>hit α β (v k).q (v k).p) C unit
    (fun k=>(v k).ascending) ?_ (fun k=>copy_block α β (v k).q (v k).p)
    (fun k=>same_times (v k)) (fun k=>neighboring_times irr (v k))
  intro k
  let w:=v k
  change w.q+w.coefficient*w.r=w.r+w.q ∨ 2*w.r+w.q ≤ w.q+w.coefficient*w.r
  rcases (w.coeff_pos).eq_or_lt with eq|lt
  · left;rw [←eq,one_mul,Nat.add_comm]
  · right
    have h:=Nat.mul_le_mul_right w.r (show 2 ≤ w.coefficient by omega)
    omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- MechanicalFactorDiscrepancy
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set
def disc (α : ℝ) (P : ℕ→ℤ) (h : ℕ) : ℝ := (P h:ℝ)-h*α
def mechanicalPrefix (α : ℝ) (P : ℕ→ℤ) (L : ℕ) : Prop :=
  ∃ β∈Ico (0:ℝ) 1,∀ h≤L,⌊β+h*α⌋=P h
theorem intercept_iff_spread {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0) :
    mechanicalPrefix α P L ↔ ∀ i≤L,∀ j≤L,disc α P j-disc α P i<1 := by
  have z:disc α P 0=0:=by simp [disc,start]
  constructor
  · rintro ⟨β,_,word⟩ i hi j hj
    obtain ⟨a,_⟩:=Int.floor_eq_iff.mp (word j hj)
    obtain ⟨_,b⟩:=Int.floor_eq_iff.mp (word i hi)
    unfold disc;linarith only [a,b]
  · intro legal
    let s:=Finset.range (L+1)
    have mem (h:ℕ) : h∈s ↔ h≤L:=by simp [s,Nat.lt_succ_iff]
    have zero:0∈s:=(mem 0).mpr (by omega)
    obtain ⟨t,ht,great⟩:=s.exists_max_image (disc α P) ⟨0,zero⟩
    have tp:0≤disc α P t:=by simpa only [z] using great 0 zero
    have tl:disc α P t<1:=by simpa only [z,sub_zero] using legal 0 (by omega) t ((mem t).mp ht)
    refine ⟨disc α P t,⟨tp,tl⟩,?_⟩
    intro h hh
    apply Int.floor_eq_iff.mpr
    obtain ⟨a,b⟩:=And.intro (great h ((mem h).mpr hh)) (legal h hh t ((mem t).mp ht))
    unfold disc at *;constructor <;> linarith only [a,b]
def properBalanced (α : ℝ) (P : ℕ→ℤ) (L : ℕ) : Prop :=
  ∀ i j:ℕ,i<j → j≤L → j-i<L → |disc α P j-disc α P i|<1
theorem failure_at_ends {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) : 1≤|disc α P L| := by
  by_contra! total
  apply bad
  rw [intercept_iff_spread start]
  have z:disc α P 0=0:=by simp [disc,start]
  have both (i j:ℕ) (ij:i<j) (last:j≤L) : |disc α P j-disc α P i|<1:=by
    by_cases len:j-i<L
    · exact proper i j ij last len
    · have a:i=0:=by omega
      have b:j=L:=by omega
      simpa only [a,b,z,sub_zero] using total
  intro i hi j hj
  rcases lt_trichotomy i j with u|u|u
  · exact (abs_lt.mp (both i j u hj)).2
  · simp [u]
  · linarith only [(abs_lt.mp (both j i u hi)).1]
theorem forbidden_prefixes {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0) (two : 2≤L)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) :
    (P L=⌈L*α⌉+1 ∧ ∀ h:ℕ,0<h → h<L → P h=⌈h*α⌉ ∧
      (⌈L*α⌉:ℤ)-(L:ℝ)*α < (⌈h*α⌉:ℤ)-(h:ℝ)*α) ∨
    (P L=⌊L*α⌋-1 ∧ ∀ h:ℕ,0<h → h<L → P h=⌊h*α⌋ ∧
      (L:ℝ)*α-(⌊L*α⌋:ℤ) < (h:ℝ)*α-(⌊h*α⌋:ℤ)) := by
  have z:disc α P 0=0:=by simp [disc,start]
  have sides (h:ℕ) (hp:0<h) (hl:h<L) :
      |disc α P h|<1 ∧ |disc α P L-disc α P h|<1 := by
    have a:=proper 0 h hp hl.le (by omega);rw [z,sub_zero] at a
    exact ⟨a,proper h L hl le_rfl (by omega)⟩
  have one:=sides 1 (by decide) (by omega)
  have total: -2<disc α P L ∧ disc α P L<2:=by
    obtain ⟨a,b⟩:=abs_lt.mp one.1
    obtain ⟨c,d⟩:=abs_lt.mp one.2
    constructor <;> linarith only [a,b,c,d]
  have fail:=failure_at_ends start proper bad
  rcases le_total 0 (disc α P L) with pos|neg
  · rw [abs_of_nonneg pos] at fail
    have end_:⌈(L:ℝ)*α⌉=P L-1:=by
      apply Int.ceil_eq_iff.mpr
      unfold disc at total fail;push_cast;constructor <;> linarith only [total.2,fail]
    left;refine ⟨by omega,?_⟩
    intro h hp hl
    have e:=sides h hp hl
    have a:=(abs_lt.mp e.1).2;have b:=(abs_lt.mp e.2).2
    have id:⌈(h:ℝ)*α⌉=P h:=by
      apply Int.ceil_eq_iff.mpr
      unfold disc at a b fail;constructor <;> linarith only [a,b,fail]
    refine ⟨id.symm,?_⟩
    rw [id,end_];push_cast;unfold disc at b;linarith only [b]
  · rw [abs_of_nonpos neg] at fail
    have end_:⌊(L:ℝ)*α⌋=P L+1:=by
      apply Int.floor_eq_iff.mpr
      unfold disc at total fail;push_cast;constructor <;> linarith only [total.1,fail]
    right;refine ⟨by omega,?_⟩
    intro h hp hl
    have e:=sides h hp hl
    have a:=(abs_lt.mp e.1).1;have b:=(abs_lt.mp e.2).1
    have id:⌊(h:ℝ)*α⌋=P h:=by
      apply Int.floor_eq_iff.mpr
      unfold disc at a b fail;constructor <;> linarith only [a,b,fail]
    refine ⟨id.symm,?_⟩
    rw [id,end_];push_cast;unfold disc at b;linarith only [b]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- MechanicalFareyRecords
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
theorem record_lattice {a b m n p q : ℤ} (det : a*n-b*m=1) :
    (n*p-b*q)*m+(a*q-m*p)*n=q ∧ (n*p-b*q)*a+(a*q-m*p)*b=p := by
  constructor
  · linear_combination q*det
  · linear_combination p*det
theorem record_coordinates {α : ℝ} {a b m n p q : ℤ} (det : a*n-b*m=1)
    (mp : 0 < m) (np : 0<n) (qp : 0<q) (upper : 0<(a:ℝ)-m*α) (lower : 0<(n:ℝ)*α-b)
    (improved : (0<(p:ℝ)-q*α ∧ (p:ℝ)-q*α<a-m*α) ∨
      (0<(q:ℝ)*α-p ∧ (q:ℝ)*α-p<n*α-b)) :
    1≤n*p-b*q ∧ 1≤a*q-m*p := by
  let u:=n*p-b*q
  let v:=a*q-m*p
  obtain ⟨dx,dy⟩:=record_lattice (p:=p) (q:=q) det
  change u*m+v*n=q at dx;change u*a+v*b=p at dy
  have rx:(u:ℝ)*m+v*n=q:=by exact_mod_cast dx
  have ry:(u:ℝ)*a+v*b=p:=by exact_mod_cast dy
  let A:ℝ:=a-m*α
  let B:ℝ:=n*α-b
  have id:(p:ℝ)-q*α=u*A-v*B:=by dsimp[A,B];linear_combination ry.symm - α*rx.symm
  have AP:0<A:=upper;have BP:0<B:=lower
  have notBoth:¬(u≤0 ∧ v≤0):=by
    rintro ⟨x,y⟩
    have z:=add_nonpos (mul_nonpos_of_nonpos_of_nonneg x mp.le) (mul_nonpos_of_nonpos_of_nonneg y np.le)
    omega
  change 1≤u ∧ 1≤v
  constructor
  · by_contra! h
    have uv:u≤0:=by omega
    have vp:1≤v:=by omega
    have ur:(u:ℝ)≤0:=by exact_mod_cast uv
    have vr:(1:ℝ)≤v:=by exact_mod_cast vp
    have z:u*A-v*B≤ -B:=by nlinarith only [mul_nonpos_of_nonpos_of_nonneg ur AP.le,mul_le_mul_of_nonneg_right vr BP.le]
    rcases improved with h|h
    · linarith only [h.1,id,z,BP]
    · change _ ∧ _<B at h;linarith only [h.2,id,z]
  · by_contra! h
    have vv:v≤0:=by omega
    have up:1≤u:=by omega
    have vr:(v:ℝ)≤0:=by exact_mod_cast vv
    have ur:(1:ℝ)≤u:=by exact_mod_cast up
    have z:A≤u*A-v*B:=by nlinarith only [mul_nonpos_of_nonpos_of_nonneg vr BP.le,mul_le_mul_of_nonneg_right ur AP.le]
    rcases improved with h|h
    · change _ ∧ _<A at h;linarith only [h.2,id,z]
    · linarith only [h.1,id,z,AP]
theorem first_improvement {α : ℝ} {a b m n p q : ℤ} (det : a*n-b*m=1)
    (mp : 0 < m) (np : 0<n) (qp : 0<q) (short : q≤ m+n)
    (upper : 0<(a:ℝ)-m*α) (lower : 0<(n:ℝ)*α-b)
    (improved : (0<(p:ℝ)-q*α ∧ (p:ℝ)-q*α<a-m*α) ∨
      (0<(q:ℝ)*α-p ∧ (q:ℝ)*α-p<n*α-b)) :
    q=m+n ∧ p=a+b := by
  obtain ⟨u,v⟩:=record_coordinates det mp np qp upper lower improved
  obtain ⟨dx,dy⟩:=record_lattice (p:=p) (q:=q) det
  have le1:=mul_le_mul_of_nonneg_right u mp.le
  have le2:=mul_le_mul_of_nonneg_right v np.le
  have eu:n*p-b*q=1:=by
    by_contra! h
    have g:=mul_lt_mul_of_pos_right (show 1<n*p-b*q by omega) mp
    linarith only [g,le2,dx,short]
  have ev:a*q-m*p=1:=by
    by_contra! h
    have g:=mul_lt_mul_of_pos_right (show 1<a*q-m*p by omega) np
    linarith only [g,le1,dx,short]
  rw [eu,ev,one_mul,one_mul] at dx dy
  exact ⟨dx.symm,dy.symm⟩
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- MinimalForbiddenPalindromes
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set
theorem reflected_prefix_sum {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) (h : ℕ) (fit : h≤ L) :
    P h+P (L-h)=P L := by
  by_cases nonzero:h=0
  · simp [nonzero,start]
  by_cases ne:h=L
  · simp [ne,start]
  have hp:0< h:=by omega
  have hl:h< L:=by omega
  have kp:0< L-h:=by omega
  have kl:L-h< L:=by omega
  have z:disc α P 0=0:=by simp [disc,start]
  have side (i:ℕ) (ip:0< i) (il:i< L) : -1< disc α P i ∧ disc α P i<1 ∧
      -1< disc α P L-disc α P i ∧ disc α P L-disc α P i<1 := by
    have b:=proper 0 i ip il.le (by omega)
    rw [z,sub_zero] at b
    exact ⟨(abs_lt.mp b).1,(abs_lt.mp b).2,abs_lt.mp (proper i L il le_rfl (by omega))⟩
  obtain ⟨a,b,c,d⟩:=side h hp hl
  obtain ⟨A,B,C,D⟩:=side (L-h) kp kl
  have large:=failure_at_ends start proper bad
  let X:=P h+P (L-h)-P L
  have eq:(X:ℝ)=disc α P h+disc α P (L-h)-disc α P L:=by
    dsimp[X,disc];rw [Nat.cast_sub fit];push_cast;ring
  have dist:(-1:ℝ)< X ∧ (X:ℝ)<1:=by
    rcases le_total 0 (disc α P L) with s|s
    · rw [abs_of_nonneg s] at large
      constructor <;> linarith only [eq,b,B,d,D,large]
    · rw [abs_of_nonpos s] at large
      constructor <;> linarith only [eq,a,A,c,C,large]
  have left:(-1:ℤ)< X:=by exact_mod_cast dist.1
  have right:X<(1:ℤ):=by exact_mod_cast dist.2
  dsimp[X] at left right;omega
theorem minimal_forbidden_palindrome {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) {i : ℕ} (fit : i< L) :
    P (i+1)-P i=P (L-i)-P (L-i-1) := by
  have x:=reflected_prefix_sum start proper bad i fit.le
  have y:=reflected_prefix_sum start proper bad (i+1) fit
  rw [show L-(i+1)=L-i-1 by omega] at y
  omega
noncomputable def upperProfile (α : ℝ) (L h:ℕ) : ℤ :=
  if h=0 then 0 else if h=L then ⌈h*α⌉+1 else ⌈h*α⌉
noncomputable def lowerProfile (α : ℝ) (L h:ℕ) : ℤ :=
  if h=0 then 0 else if h=L then ⌊h*α⌋-1 else ⌊h*α⌋
theorem upper_record_forbidden {α : ℝ} {L : ℕ} (pos : 0< L)
    (best : ∀ h:ℕ,0< h → h< L → (⌈L*α⌉:ℤ)-(L:ℝ)*α < (⌈h*α⌉:ℤ)-(h:ℝ)*α) :
    properBalanced α (upperProfile α L) L ∧ ¬mechanicalPrefix α (upperProfile α L) L := by
  let P:=upperProfile α L
  have z:disc α P 0=0:=by simp [disc,P,upperProfile]
  have e:disc α P L=(⌈L*α⌉:ℤ)-(L:ℝ)*α+1:=by dsimp[disc,P,upperProfile];simp [pos.ne'];ring
  have at_ (i:ℕ) (ip:0< i) (il:i< L):disc α P i=(⌈i*α⌉:ℤ)-(i:ℝ)*α:=by simp [disc,P,upperProfile,ip.ne',il.ne]
  have bounds (i:ℕ) : 0≤(⌈i*α⌉:ℤ)-(i:ℝ)*α ∧ (⌈i*α⌉:ℤ)-(i:ℝ)*α<1:=by
    exact ⟨sub_nonneg.mpr (Int.le_ceil _),by linarith only [Int.ceil_lt_add_one ((i:ℝ)*α)]⟩
  have inside (i:ℕ) (il:i< L):0≤ disc α P i ∧ disc α P i<1:=by
    by_cases iz:i=0
    · rw [iz,z];norm_num
    · rw [at_ i (by omega) il];exact bounds i
  constructor
  · intro i j lt cap short
    change |disc α P j-disc α P i|<1
    have x:=inside i (by omega)
    rw [abs_lt]
    by_cases last:j=L
    · subst j
      have ip:0< i:=by omega
      have g:=best i ip lt
      rw [at_ i ip lt,e]
      constructor <;> linarith only [g,(bounds i).2,(bounds L).1]
    · have y:=inside j (by omega)
      constructor <;> linarith only [x.1,x.2,y.1,y.2]
  · intro legal
    have v:=(intercept_iff_spread (P:=P) (by simp [P,upperProfile])).mp legal 0 (by omega) L le_rfl
    rw [z,e] at v
    linarith only [v,(bounds L).1]
theorem lower_record_forbidden {α : ℝ} {L : ℕ} (pos : 0< L)
    (best : ∀ h:ℕ,0< h → h< L → (L:ℝ)*α-(⌊L*α⌋:ℤ) < (h:ℝ)*α-(⌊h*α⌋:ℤ)) :
    properBalanced α (lowerProfile α L) L ∧ ¬mechanicalPrefix α (lowerProfile α L) L := by
  let P:=lowerProfile α L
  have z:disc α P 0=0:=by simp [disc,P,lowerProfile]
  have last:P L=⌊(L:ℝ)*α⌋-1:=by simp [P,lowerProfile,pos.ne']
  have e:disc α P L= -((L:ℝ)*α-(⌊L*α⌋:ℤ))-1:=by
    unfold disc;rw [last,Int.cast_sub,Int.cast_one];ring
  have at_ (i:ℕ) (ip:0< i) (il:i< L):disc α P i= -((i:ℝ)*α-(⌊i*α⌋:ℤ)):=by simp only [disc,P,lowerProfile,if_neg ip.ne',if_neg il.ne];ring
  have bounds (i:ℕ) : 0≤(i:ℝ)*α-(⌊i*α⌋:ℤ) ∧ (i:ℝ)*α-(⌊i*α⌋:ℤ)<1:=by
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one ((i:ℝ)*α)]⟩
  have inside (i:ℕ) (il:i< L): -1< disc α P i ∧ disc α P i≤0:=by
    by_cases iz:i=0
    · rw [iz,z];norm_num
    · rw [at_ i (by omega) il];constructor <;> linarith only [(bounds i).1,(bounds i).2]
  constructor
  · intro i j lt cap short
    change |disc α P j-disc α P i|<1
    have x:=inside i (by omega)
    rw [abs_lt]
    by_cases last:j=L
    · subst j
      have ip:0< i:=by omega
      have g:=best i ip lt
      rw [at_ i ip lt,e]
      constructor <;> linarith only [g,(bounds i).2,(bounds L).1]
    · have y:=inside j (by omega)
      constructor <;> linarith only [x.1,x.2,y.1,y.2]
  · intro legal
    have v:=(intercept_iff_spread (P:=P) (by simp [P,lowerProfile])).mp legal L le_rfl 0 (by omega)
    rw [z,e] at v
    linarith only [v,(bounds L).1]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- FareyForbiddenLengths
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
noncomputable def above (α : ℝ) (h : ℕ) : ℝ := (⌈(h:ℝ)*α⌉:ℤ)-(h:ℝ)*α
noncomputable def below (α : ℝ) (h : ℕ) : ℝ := (h:ℝ)*α-(⌊(h:ℝ)*α⌋:ℤ)
theorem errors_positive {α : ℝ} (irr : Irrational α) {h : ℕ} (hp : 0 < h) :
    0 < above α h ∧ 0 < below α h := by
  have ne (p:ℤ) : (h:ℝ)*α≠p:=sub_ne_zero.mp (Pair.nonzero_error irr hp p)
  exact ⟨sub_pos.mpr (lt_of_le_of_ne (Int.le_ceil _) (ne _)),
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (ne _).symm)⟩
structure FareyBracket (α : ℝ) where
  a : ℤ
  b : ℤ
  m : ℕ
  n : ℕ
  mp : 0 < m
  np : 0 < n
  det : a*n-b*m=1
  up : 0 < (a:ℝ)-m*α
  up_lt : (a:ℝ)-m*α < 1
  down : 0 < (n:ℝ)*α-b
  down_lt : (n:ℝ)*α-b < 1
namespace FareyBracket
variable {α : ℝ} (x : FareyBracket α)
theorem ends : ⌈(x.m:ℝ)*α⌉=x.a ∧ ⌊(x.n:ℝ)*α⌋=x.b := by
  constructor
  · apply Int.ceil_eq_iff.mpr;constructor <;> linarith only [x.up,x.up_lt]
  · apply Int.floor_eq_iff.mpr;constructor <;> linarith only [x.down,x.down_lt]
theorem early_bounds (irr : Irrational α) {h : ℕ} (pos : 0 < h) (short : h < x.m+x.n) :
    above α x.m ≤ above α h ∧ below α x.n ≤ below α h := by
  obtain ⟨a,b⟩:=x.ends
  have gen (p:ℤ) (better : (0 < (p:ℝ)-h*α ∧ (p:ℝ)-h*α < x.a-x.m*α) ∨
        (0 < (h:ℝ)*α-p ∧ (h:ℝ)*α-p < x.n*α-x.b)) : False := by
    obtain ⟨eq,_⟩:=first_improvement (q:=(h:ℤ)) x.det
      (by exact_mod_cast x.mp) (by exact_mod_cast x.np) (by exact_mod_cast pos)
      (by exact_mod_cast short.le) (by simpa using x.up) (by simpa using x.down) (by simpa using better)
    have e:h=x.m+x.n:=by exact_mod_cast eq
    omega
  obtain ⟨u,v⟩:=errors_positive irr pos
  constructor
  · by_contra! g
    unfold above at u g;rw [a] at g;exact gen _ (Or.inl ⟨u,g⟩)
  · by_contra! g
    unfold below at v g;rw [b] at g;exact gen _ (Or.inr ⟨v,g⟩)
theorem no_forbidden_between (irr : Irrational α) {P : ℕ→ℤ} {h : ℕ}
    (hm : x.m < h) (hn : x.n < h) (short : h < x.m+x.n) (start : P 0=0)
    (proper : properBalanced α P h) : mechanicalPrefix α P h := by
  by_contra bad
  have bounds:=x.early_bounds irr (x.mp.trans hm) short
  rcases forbidden_prefixes start (by have:=x.mp;omega) proper bad with ⟨_,g⟩|⟨_,g⟩
  · exact (not_lt_of_ge bounds.1) (g x.m x.mp hm).2
  · exact (not_lt_of_ge bounds.2) (g x.n x.np hn).2
theorem mediant_records (irr : Irrational α) :
    let L:=x.m+x.n
    let k:=x.a+x.b
    (⌈(L:ℝ)*α⌉=k ∧ 0 < (k:ℝ)-L*α ∧
      (∀ h:ℕ,0 < h → h < L → above α L < above α h) ∧ below α x.n < below α L) ∨
    (⌊(L:ℝ)*α⌋=k ∧ 0 < (L:ℝ)*α-k ∧
      (∀ h:ℕ,0 < h → h < L → below α L < below α h) ∧ above α x.m < above α L) := by
  let L:=x.m+x.n
  let k:=x.a+x.b
  change (⌈(L:ℝ)*α⌉=k ∧ _ ∧ _ ∧ _) ∨ (⌊(L:ℝ)*α⌋=k ∧ _ ∧ _ ∧ _)
  have pos:0 < L:=by dsimp[L];have:=x.mp;omega
  have ne:(L:ℝ)*α≠k:=sub_ne_zero.mp (Pair.nonzero_error irr pos k)
  have id:(k:ℝ)-L*α=((x.a:ℝ)-x.m*α)-((x.n:ℝ)*α-x.b):=by dsimp[k,L];push_cast;ring
  obtain ⟨a,b⟩:=x.ends
  rcases lt_or_gt_of_ne ne with s|s
  · have ceil:⌈(L:ℝ)*α⌉=k:=by
      apply Int.ceil_eq_iff.mpr;constructor <;> linarith only [x.up_lt,x.down,id,s]
    have floor:⌊(L:ℝ)*α⌋=k-1:=by
      apply Int.floor_eq_iff.mpr;push_cast;constructor <;> linarith only [x.up_lt,x.down,id,s]
    refine Or.inl ⟨ceil,sub_pos.mpr s,?_,?_⟩
    · intro h hp hl
      apply lt_of_lt_of_le _ (x.early_bounds irr hp hl).1
      unfold above;rw [ceil,a];linarith only [id,x.down]
    · change below α x.n < below α L;unfold below;rw [floor,b,Int.cast_sub,Int.cast_one];linarith only [id,x.up_lt]
  · have floor:⌊(L:ℝ)*α⌋=k:=by
      apply Int.floor_eq_iff.mpr;constructor <;> linarith only [x.down_lt,x.up,id,s]
    have ceil:⌈(L:ℝ)*α⌉=k+1:=by
      apply Int.ceil_eq_iff.mpr;push_cast;constructor <;> linarith only [x.down_lt,x.up,id,s]
    refine Or.inr ⟨floor,sub_pos.mpr s,?_,?_⟩
    · intro h hp hl
      apply lt_of_lt_of_le _ (x.early_bounds irr hp hl).2
      unfold below;rw [floor,b];linarith only [id,x.up]
    · change above α x.m < above α L;unfold above;rw [ceil,a,Int.cast_add,Int.cast_one];linarith only [id,x.down_lt]
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- PalindromeFactorTest
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
def subcounts (P : ℕ→ℤ) (t h : ℕ) : ℤ := P (t+h)-P t
theorem shifted_disc (α : ℝ) (P : ℕ→ℤ) (t i j : ℕ) (ij : i ≤ j) :
    disc α (subcounts P t) j-disc α (subcounts P t) i =
      disc α (subcounts P (t+i)) (j-i) := by
  unfold disc subcounts
  rw [show t+i+(j-i)=t+j by omega,Nat.cast_sub ij]
  push_cast;ring
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- FareyForbiddenProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
variable {α : ℝ} (x : FareyBracket α)
theorem unique_forbidden_profile (irr : Irrational α) :
    let L:=x.m+x.n
    let W:=if (L:ℝ)*α < (x.a+x.b:ℤ) then upperProfile α L else lowerProfile α L
    properBalanced α W L ∧ ¬mechanicalPrefix α W L ∧
      ∀ P:ℕ→ℤ,P 0=0 → properBalanced α P L → ¬mechanicalPrefix α P L →
        ∀ h≤L,P h=W h := by
  let L:=x.m+x.n
  let k:=x.a+x.b
  have pos:0 < L:=by dsimp[L];have:=x.mp;omega
  have two:2≤L:=by dsimp[L];have:=x.mp;have:=x.np;omega
  have ml:x.m < L:=by dsimp[L];have:=x.np;omega
  have nl:x.n < L:=by dsimp[L];have:=x.mp;omega
  rcases x.mediant_records irr with ⟨_,sign,record_,other⟩|⟨_,sign,record_,other⟩
  · dsimp only
    rw [if_pos (sub_pos.mp sign)]
    have good:=upper_record_forbidden pos record_
    refine ⟨good.1,good.2,?_⟩
    intro P z proper bad h fit
    rcases forbidden_prefixes z two proper bad with ⟨last,pre⟩|⟨_,pre⟩
    · change P h=upperProfile α L h
      by_cases hz:h=0
      · simp [hz,z,upperProfile]
      by_cases hl:h=L
      · subst h;simpa [upperProfile,pos.ne'] using last
      · simpa [upperProfile,hz,hl] using (pre h (by omega) (by omega)).1
    · exact False.elim ((not_lt_of_ge other.le) (pre x.n x.np nl).2)
  · dsimp only
    rw [if_neg (not_lt_of_ge (sub_pos.mp sign).le)]
    have good:=lower_record_forbidden pos record_
    refine ⟨good.1,good.2,?_⟩
    intro P z proper bad h fit
    rcases forbidden_prefixes z two proper bad with ⟨_,pre⟩|⟨last,pre⟩
    · exact False.elim ((not_lt_of_ge other.le) (pre x.m x.mp ml).2)
    · change P h=lowerProfile α L h
      by_cases hz:h=0
      · simp [hz,z,lowerProfile]
      by_cases hl:h=L
      · subst h;simpa [lowerProfile,pos.ne'] using last
      · simpa [lowerProfile,hz,hl] using (pre h (by omega) (by omega)).1
theorem ceil_floor_gap (irr : Irrational α) {r:ℕ} (rp:0 < r) :
    ⌈(r:ℝ)*α⌉=⌊(r:ℝ)*α⌋+1 := by
  apply Int.ceil_eq_iff.mpr
  rw [Int.cast_add,Int.cast_one]
  have low:0 < below α r:=(errors_positive irr rp).2
  unfold below at low
  constructor <;> linarith only [low,Int.lt_floor_add_one ((r:ℝ)*α)]
theorem upper_parent_split (irr : Irrational α) {r:ℕ} (rp : 0 < r) (rm : r < x.m) :
    ⌈((x.m-r:ℕ):ℝ)*α⌉=x.a-⌊(r:ℝ)*α⌋ := by
  have ub:=(x.early_bounds irr rp (by have:=x.np;omega)).1
  unfold above at ub
  rw [x.ends.1,ceil_floor_gap irr rp,Int.cast_add,Int.cast_one] at ub
  have ne:((x.m-r:ℕ):ℝ)*α≠(x.a-⌊(r:ℝ)*α⌋-1:ℤ):=sub_ne_zero.mp (Pair.nonzero_error irr (show 0 < x.m-r by omega) _)
  rw [Nat.cast_sub rm.le] at ne
  push_cast at ne
  apply Int.ceil_eq_iff.mpr
  rw [Nat.cast_sub rm.le,Int.cast_sub]
  constructor
  · apply lt_of_le_of_ne
    · linarith only [ub]
    · exact ne.symm
  · have low:=Int.floor_le ((r:ℝ)*α)
    linarith only [x.up,low]
theorem lower_parent_split (irr : Irrational α) {r:ℕ} (rp : 0 < r) (rn : r < x.n) :
    ⌊((x.n-r:ℕ):ℝ)*α⌋=x.b-⌈(r:ℝ)*α⌉ := by
  have lb:=(x.early_bounds irr rp (by have:=x.mp;omega)).2
  unfold below at lb
  rw [x.ends.2] at lb
  have gap:=ceil_floor_gap irr rp
  have ne:((x.n-r:ℕ):ℝ)*α≠(x.b-⌈(r:ℝ)*α⌉+1:ℤ):=sub_ne_zero.mp (Pair.nonzero_error irr (show 0 < x.n-r by omega) _)
  rw [Nat.cast_sub rn.le] at ne
  push_cast at ne
  apply Int.floor_eq_iff.mpr
  rw [Nat.cast_sub rn.le,Int.cast_sub]
  constructor
  · linarith only [x.down,Int.le_ceil ((r:ℝ)*α)]
  · apply lt_of_le_of_ne _ ne
    rw [gap,Int.cast_add,Int.cast_one]
    linarith only [lb]
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- ForcedPalindromeContext
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
def shortCounts (α : ℝ) (Q : ℕ→ℤ) (L : ℕ) : Prop :=
  ∀ t h:ℕ,0 < h → h < L → ⌊(h:ℝ)*α⌋ ≤ subcounts Q t h ∧ subcounts Q t h ≤ ⌈(h:ℝ)*α⌉
theorem subcounts_join (Q:ℕ→ℤ) (t r s:ℕ) :
    subcounts Q t r+subcounts Q (t+r) s=subcounts Q t (r+s) := by
  unfold subcounts;rw [Nat.add_assoc];ring
theorem shortCounts.proper {α:ℝ} {Q:ℕ→ℤ} {L:ℕ} (short : shortCounts α Q L) (t:ℕ) :
    properBalanced α (subcounts Q t) L := by
  intro i j ij _ len
  rw [shifted_disc _ _ _ _ _ ij.le,abs_lt]
  obtain ⟨a,b⟩:=short (t+i) (j-i) (by omega) len
  have A: (⌊((j-i:ℕ):ℝ)*α⌋:ℝ)≤ subcounts Q (t+i) (j-i):=by exact_mod_cast a
  have B: (subcounts Q (t+i) (j-i):ℝ)≤(⌈((j-i:ℕ):ℝ)*α⌉:ℤ):=by exact_mod_cast b
  unfold disc
  constructor <;> linarith only [A,B,Int.lt_floor_add_one (((j-i:ℕ):ℝ)*α),Int.ceil_lt_add_one (((j-i:ℕ):ℝ)*α)]
theorem context_sums (Q:ℕ→ℤ) {t L m r:ℕ} (rm:r≤ m) (ml:m≤ L)
    (sym:subcounts Q t (m-r)+subcounts Q t (L-(m-r))=subcounts Q t L) :
    subcounts Q t (m-r)+subcounts Q (t+L) r=subcounts Q (t+(L-(m-r))) m ∧
      (r≤ t → subcounts Q (t-r) r+subcounts Q t (m-r)=subcounts Q (t-r) m) := by
  have len:m-r≤ L:=by omega
  have z:=subcounts_join Q t (L-(m-r)) (m-r)
  rw [show L-(m-r)+(m-r)=L by omega] at z
  have y:=subcounts_join Q (t+(L-(m-r))) (m-r) r
  rw [show t+(L-(m-r))+(m-r)=t+L by omega,show m-r+r=m by omega] at y
  refine ⟨by omega,?_⟩
  intro rt
  have v:=subcounts_join Q (t-r) r (m-r)
  rwa [show t-r+r=t by omega,show r+(m-r)=m by omega] at v
namespace FareyBracket
variable {α:ℝ} (x:FareyBracket α)
theorem forced_exterior (irr:Irrational α) {Q:ℕ→ℤ} {t:ℕ}
    (short:shortCounts α Q (x.m+x.n)) (bad:¬mechanicalPrefix α (subcounts Q t) (x.m+x.n)) :
    let L:=x.m+x.n
    if (L:ℝ)*α < (x.a+x.b:ℤ) then
      ∀ r:ℕ,0 < r → r < x.m →
        subcounts Q (t+L) r=⌊(r:ℝ)*α⌋ ∧ (r≤ t → subcounts Q (t-r) r=⌊(r:ℝ)*α⌋)
    else
      ∀ r:ℕ,0 < r → r < x.n →
        subcounts Q (t+L) r=⌈(r:ℝ)*α⌉ ∧ (r≤ t → subcounts Q (t-r) r=⌈(r:ℝ)*α⌉) := by
  let L:=x.m+x.n
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have ml:x.m < L:=by dsimp[L];have:=x.np;omega
  have nl:x.n < L:=by dsimp[L];have:=x.mp;omega
  have proper:=short.proper t
  have all_:=(x.unique_forbidden_profile irr).2.2 P z proper bad
  dsimp only at all_ ⊢
  split <;> rename_i sign
  · rw [if_pos sign] at all_
    intro r rp rm
    let d:=x.m-r
    have dp:0 < d:=by dsimp[d];omega
    have dl:d < L:=by dsimp[d];omega
    have v:=all_ d dl.le
    change P d=upperProfile α L d at v
    rw [upperProfile,if_neg dp.ne',if_neg dl.ne,x.upper_parent_split irr rp rm] at v
    have sym:=reflected_prefix_sum z proper bad d dl.le
    obtain ⟨sums,mirror⟩:=context_sums Q rm.le ml.le sym
    have bound:= (short (t+(L-d)) x.m x.mp ml).2
    rw [x.ends.1] at bound
    have lo:=(short (t+L) r rp (rm.trans ml)).1
    change subcounts Q t d=_ at v
    change subcounts Q t d+subcounts Q (t+L) r=subcounts Q (t+(L-d)) x.m at sums
    refine ⟨by change subcounts Q (t+L) r=_;omega,?_⟩
    intro rt
    have upper:=(short (t-r) x.m x.mp ml).2
    rw [x.ends.1] at upper
    have low:=(short (t-r) r rp (rm.trans ml)).1
    have sum:=mirror rt
    change subcounts Q (t-r) r+subcounts Q t d=subcounts Q (t-r) x.m at sum
    omega
  · rw [if_neg sign] at all_
    intro r rp rn
    let d:=x.n-r
    have dp:0 < d:=by dsimp[d];omega
    have dl:d < L:=by dsimp[d];omega
    have v:=all_ d dl.le
    change P d=lowerProfile α L d at v
    rw [lowerProfile,if_neg dp.ne',if_neg dl.ne,x.lower_parent_split irr rp rn] at v
    have sym:=reflected_prefix_sum z proper bad d dl.le
    obtain ⟨sums,mirror⟩:=context_sums Q rn.le nl.le sym
    have bound:= (short (t+(L-d)) x.n x.np nl).1
    rw [x.ends.2] at bound
    have hi:=(short (t+L) r rp (rn.trans nl)).2
    change subcounts Q t d=_ at v
    change subcounts Q t d+subcounts Q (t+L) r=subcounts Q (t+(L-d)) x.n at sums
    refine ⟨by change subcounts Q (t+L) r=_;omega,?_⟩
    intro rt
    have lower:=(short (t-r) x.n x.np nl).1
    rw [x.ends.2] at lower
    have high:=(short (t-r) r rp (rn.trans nl)).2
    have sum:=mirror rt
    change subcounts Q (t-r) r+subcounts Q t d=subcounts Q (t-r) x.n at sum
    omega
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- UnimodularReturnGap
namespace MinkowskiSeparation.ReturnGap
/-- Bounds for the four bilinear expansion ratios at the extreme past and future eigenrays. -/
theorem four_rates {A B h:ℝ} (a:3 ≤ A) (b:3 ≤ B) (hp:0 < h)
    (comm:h*((A-1/A)*(B-1/B)+h)=1):
    let K:=A*B
    let τ:=K+1/K+h
    let U:=K+max (A/(A-1/A)) (B/(B-1/B))*h
    K ≤ U ∧ U < τ ∧ τ^2 < K^2+8:=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  let K:=A*B
  have kp:0 < K:=mul_pos ap bp
  have k9:9 ≤ K:=by dsimp [K];nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),a,b]
  have floor_ (x:ℝ) (big:3 ≤ x): (8/9:ℝ)*x ≤ x-1/x:=by
    have pos:0 < x:=by linarith
    have tiny:1/x ≤ x/9:=(div_le_iff₀ pos).mpr (by nlinarith only [sq_nonneg (x-3),big])
    linarith
  have pa:0 < A-1/A:=by linarith [floor_ A a]
  have pb:0 < B-1/B:=by linarith [floor_ B b]
  have D:((8/9:ℝ)*A)*((8/9:ℝ)*B) ≤ (A-1/A)*(B-1/B):=mul_le_mul (floor_ A a) (floor_ B b) (by positivity) pa.le
  have hk:h*K < 3/2:=by
    have d:=mul_le_mul_of_nonneg_left D hp.le
    dsimp [K];nlinarith only [d,comm,sq_pos_of_pos hp]
  have q (x:ℝ) (big:3 ≤ x):x/(x-1/x) ≤ 9/8:=by
    have p:=floor_ x big
    apply (div_le_iff₀ (by linarith : 0 < x-1/x)).mpr;linarith
  have hsmall:h < (3/2)/K:=(lt_div_iff₀ kp).mpr hk
  have frac:1/K ≤ 1/9:=(one_div_le_one_div_of_le (by norm_num) k9)
  have hs:h < 1/6:=by
    apply hsmall.trans_le
    apply (div_le_iff₀ kp).mpr;linarith only [k9]
  have total:0 < 1/K+h:=by positivity
  have total1:1/K+h < 1:=by linarith
  have sq:(1/K+h)^2 < 1:=by nlinarith only [mul_pos total (sub_pos.mpr total1),total1]
  have kdiv:K*(1/K)=1:=by field_simp
  have bound:=max_le (q A a) (q B b)
  have ax:0 < A/(A-1/A):=div_pos ap pa
  have up:0 ≤ max (A/(A-1/A)) (B/(B-1/B)):=(le_max_left ..).trans' ax.le
  change K ≤ K+_*h ∧ K+_*h < K+1/K+h ∧ (K+1/K+h)^2 < K^2+8
  refine ⟨by linarith only [mul_nonneg up hp.le],?_,?_⟩
  · have mh:=mul_le_mul_of_nonneg_right bound hp.le
    have s:h/8 < 1/K:=(lt_div_iff₀ kp).mpr (by nlinarith only [hk])
    linarith only [mh,s]
  · nlinarith only [hk,sq,kdiv]
/-- The square of the trace cannot occupy the eight-integer ambiguity interval. -/
theorem trace_gap (τ L:ℕ) (big:6 ≤ L) (parity:τ%2=1-L%2):
    τ^2 < 2^L ∨ 2^L+8 ≤ τ^2:=by
  by_contra! bad
  rcases Nat.mod_two_eq_zero_or_one L with even|odd
  · let m:=L/2
    have eq:L=m+m:=by dsimp [m];omega
    let k:=2^m
    have pow:2^L=k^2:=by change 2^L=(2^m)^2;rw [eq,pow_add,pow_two]
    have m3:3 ≤ m:=by dsimp [m];omega
    have k8:8 ≤ k:=Nat.pow_le_pow_right (by decide : 0 < 2) m3
    have pk:k%2=0:=by
      change 2^m%2=0
      have hm:m=m-1+1:=by omega
      conv_lhs=>arg 1;rw [hm,pow_succ]
      simp
    have ne:τ≠k:=by intro h;rw [h,pk,even] at parity;omega
    rw [pow] at bad
    have lt:k < τ:=by
      by_contra! h
      have less:τ < k:=lt_of_le_of_ne h ne
      have bad_:=Nat.pow_lt_pow_left less (by decide : 2≠0)
      exact (not_lt_of_ge bad.1) bad_
    have lower: (k+1)^2 ≤ τ^2:=Nat.pow_le_pow_left (by omega) 2
    nlinarith only [lower,bad.2,k8]
  · have evenT:τ%2=0:=by omega
    let r:=τ/2
    have eq:τ=2*r:=by dsimp [r];omega
    let m:=L-2
    have l:L=m+2:=by dsimp [m];omega
    have p:2^L=4*2^m:=by rw [l,pow_add];ring
    have rpow:τ^2=4*r^2:=by rw [eq];ring
    rw [p,rpow] at bad
    have either:r^2=2^m ∨ r^2=2^m+1:=by omega
    have m4:4 ≤ m:=by dsimp [m];omega
    have mOdd:m%2=1:=by dsimp [m];omega
    rcases either with same|next
    · have h:=congrArg (fun k:ℕ=>padicValNat 2 k) same
      letI : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
      change padicValNat 2 (r^2)=padicValNat 2 (2^m) at h
      rw [padicValNat.pow,padicValNat.prime_pow] at h
      omega
    · have large:16 ≤ 2^m:=Nat.pow_le_pow_right (by decide : 0 < 2) m4
      have r3:3 < r:=by nlinarith only [next,large]
      have prod:(r-1)*(r+1)=2^m:=by
        have rpos:r-1+1=r:=by omega
        nlinarith only [next,rpos,congrArg (fun k:ℕ=>k*(r+1)) rpos]
      have A:r-1 ∣ 2^m:=⟨r+1,prod.symm⟩
      have B:r+1 ∣ 2^m:=⟨r-1,by rw [Nat.mul_comm,prod]⟩
      obtain ⟨i,_,ai⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp A
      obtain ⟨j,_,bj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp B
      have ij:i < j:=by by_contra! h;have v:=Nat.pow_le_pow_right (by decide : 0 < 2) h;omega
      have more:2^i*2 ≤ 2^j:=by rw [←pow_succ];exact Nat.pow_le_pow_right (by decide) ij
      omega
end MinkowskiSeparation.ReturnGap
end

section
-- ReturnTraceMutation
namespace MinkowskiSeparation.ReturnGap
def FrickeFive (x y z:ℤ):Prop:=x^2+y^2+z^2-x*y*z=5
theorem mutateFricke {x y z:ℤ} (h:FrickeFive x y z):
    FrickeFive z y (y*z-x) ∧ FrickeFive x z (x*z-y):=by
  unfold FrickeFive at *
  constructor <;> linear_combination h
theorem fareyCounts {m n i j:ℤ} (h:i*n-j*m=1):
    (i+j)*n-j*(m+n)=1 ∧ i*(m+n)-(i+j)*m=1:=by
  constructor <;> linear_combination h
theorem parityMutation {m n x y z:ℤ} (odd:m%2=1 ∨ n%2=1)
    (xa:x%2=1-m%2) (yb:y%2=1-n%2) (zc:z%2=1-(m+n)%2):
    (y*z-x)%2=1-(m+2*n)%2 ∧ (x*z-y)%2=1-(2*m+n)%2:=by
  have first:(y*z-x)%2 = ((y%2)*(z%2)%2-x%2)%2:=by
    rw [Int.sub_emod (y*z) x,Int.mul_emod y z]
  have second:(x*z-y)%2 = ((x%2)*(z%2)%2-y%2)%2:=by
    rw [Int.sub_emod (x*z) y,Int.mul_emod x z]
  rw [first,second,xa,yb,zc]
  rcases Int.emod_two_eq_zero_or_one m with hm|hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn|hn <;>
    rw [hm,hn] <;> omega
theorem growingTraces {x y z:ℤ} (support:3 ≤ min x y) (bound:max x y ≤ z):
    max z y ≤ y*z-x ∧ max x z ≤ x*z-y:=by
  have xx:3 ≤ x:=(le_min_iff.mp support).1
  have yy:3 ≤ y:=(le_min_iff.mp support).2
  have xz: x ≤ z:=(max_le_iff.mp bound).1
  have yz: y ≤ z:=(max_le_iff.mp bound).2
  have pa:=mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ z by omega)
  have pb:=mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ z by omega)
  rw [max_eq_left yz,max_eq_right xz]
  constructor <;> nlinarith
end MinkowskiSeparation.ReturnGap
end

section
-- ChristoffelCuts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
theorem affine_sign {m H A B s:ℤ} (mp:0 < m) (hp:0 < H) (sp:0≤ s) (sh:s < H)
    (id:m*A=H*B+s) : 0≤ A ↔ 0≤ B := by
  constructor
  · intro a
    by_contra! neg
    have cap:B≤ -1:=by omega
    have v:=mul_le_mul_of_nonneg_left cap hp.le
    have u:=mul_nonneg mp.le a
    linarith only [v,u,id,sh]
  · intro b
    apply nonneg_of_mul_nonneg_right _ mp
    rw [id];exact add_nonneg (mul_nonneg hp.le b) sp
def count (k M h:ℤ):ℤ := h*k/M
theorem left_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hn:0≤ h) (hl:h < m+n) (j:ℤ) :
    j*(m+n)≤ h*(a+b) ↔ j*n≤ h*b := by
  have id:n*(h*(a+b)-j*(m+n))=(m+n)*(h*b-j*n)+h:=by linear_combination h*det
  have eq:=affine_sign np (show 0 < m+n by omega) hn hl id
  omega
theorem upper_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hp:0 < h) (hl:h≤ m+n) (j:ℤ) :
    j*(m+n)≤ h*(a+b) ↔ j*m < h*a := by
  have id:m*(h*(a+b)-j*(m+n))=(m+n)*(h*a-j*m-1)+(m+n-h):=by linear_combination -h*det
  have eq:=affine_sign mp (show 0 < m+n by omega) (show 0≤ m+n-h by omega) (show m+n-h < m+n by omega) id
  omega
theorem right_cut {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {r:ℤ} (rp:0≤ r) (rm:r≤ m) (j:ℤ) :
    (b+j)*(m+n)≤(n+r)*(a+b) ↔ j*m≤ r*a := by
  have id:m*((n+r)*(a+b)-(b+j)*(m+n))=(m+n)*(r*a-j*m)+(m-r):=by linear_combination (m-r)*det
  have eq:=affine_sign mp (show 0 < m+n by omega) (show 0≤ m-r by omega) (show m-r < m+n by omega) id
  omega
theorem prefix_lower {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hn:0≤ h) (hl:h < m+n) : count (a+b) (m+n) h=count b n h := by
  have cuts (j:ℤ) : j≤ count (a+b) (m+n) h ↔ j≤ count b n h:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le np]
    exact left_cut det mp np hn hl j
  exact le_antisymm ((cuts _).mp le_rfl) ((cuts _).mpr le_rfl)
theorem prefix_upper {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {h:ℤ} (hp:0 < h) (hl:h≤ m+n) : count (a+b) (m+n) h=(h*a-1)/m := by
  have cuts (j:ℤ) : j≤ count (a+b) (m+n) h ↔ j≤(h*a-1)/m:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le mp]
    have z:=upper_cut det mp np hp hl j;omega
  exact le_antisymm ((cuts _).mp le_rfl) ((cuts _).mpr le_rfl)
theorem prefix_right {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {r:ℤ} (rp:0≤ r) (rm:r≤ m) : count (a+b) (m+n) (n+r)=b+count a m r := by
  have cuts (j:ℤ) : b+j≤ count (a+b) (m+n) (n+r) ↔ j≤ count a m r:=by
    unfold count
    rw [Int.le_ediv_iff_mul_le (show 0 < m+n by omega),Int.le_ediv_iff_mul_le mp]
    exact right_cut det mp np rp rm j
  have i:count (a+b) (m+n) (n+r)-b≤ count a m r:=(cuts _).mp (by omega)
  have j:=(cuts (count a m r)).mpr le_rfl
  omega
theorem irrational_cut {α:ℝ} {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    (up:(m:ℝ)*α < a) (down:(b:ℝ) < n*α) {h:ℤ} (hp:0 < h) (hl:h < m+n) :
    ⌊(h:ℝ)*α⌋=count (a+b) (m+n) h := by
  let j:=count (a+b) (m+n) h
  have jcut:j*(m+n)≤ h*(a+b):=(Int.le_ediv_iff_mul_le (show 0 < m+n by omega)).mp (le_rfl (a:=j))
  have next:¬(j+1)*(m+n)≤ h*(a+b):=by
    intro v
    have g:j+1≤ j:=(Int.le_ediv_iff_mul_le (show 0 < m+n by omega)).mpr v
    omega
  have l:=(left_cut det mp np hp.le hl j).mp jcut
  have u:=(mt (upper_cut det mp np hp hl.le (j+1)).mpr next)
  have u':h*a≤(j+1)*m:=by omega
  have left:(j:ℝ)*n≤ h*b:=by exact_mod_cast l
  have right:(h:ℝ)*a≤(j+1)*m:=by exact_mod_cast u'
  have hr:0 < (h:ℝ):=by exact_mod_cast hp
  have nr:0 < (n:ℝ):=by exact_mod_cast np
  have mr:0 < (m:ℝ):=by exact_mod_cast mp
  have lower:=left.trans_lt (mul_lt_mul_of_pos_left down hr)
  have upper:=(mul_lt_mul_of_pos_left up hr).trans_le right
  apply Int.floor_eq_iff.mpr
  change (j:ℝ)≤ h*α ∧ (h:ℝ)*α< j+1
  constructor
  · apply le_of_lt ((mul_lt_mul_iff_left₀ nr).mp _)
    nlinarith only [lower]
  · apply (mul_lt_mul_iff_left₀ mr).mp
    nlinarith only [upper]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
end

section
-- ChristoffelWords
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
def digit (a m h:ℤ) : Bool:=decide (count a m (h+1)=count a m h)
def word (a:ℤ) (m:ℕ) : List Bool:=List.ofFn (fun i:Fin m=>digit a m i)
theorem word_get (a:ℤ) (m i:ℕ) (fit:i < (word a m).length) : (word a m)[i]=digit a m i:=by
  simp [word]
theorem lower_digit {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {i:ℤ} (hz:0≤ i) (fit:i < n) : digit (a+b) (m+n) i=digit b n i := by
  unfold digit
  rw [prefix_lower det mp np (show 0≤ i+1 by omega) (by omega),prefix_lower det mp np hz (by omega)]
theorem right_digit {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {i:ℤ} (hz:0≤ i) (fit:i < m) : digit (a+b) (m+n) (n+i)=digit a m i := by
  unfold digit
  rw [show n+i+1=n+(i+1) by omega,prefix_right det mp np (show 0≤ i+1 by omega) (by omega),
    prefix_right det mp np hz fit.le]
  simp
theorem word_mediant {a b:ℤ} {m n:ℕ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n) :
    word (a+b) (m+n)=word b n++word a m := by
  apply List.ext_getElem
  · simp [word,Nat.add_comm]
  · intro i left right
    rw [word_get]
    rw [Nat.cast_add]
    by_cases old:i< n
    · rw [List.getElem_append_left (by simpa [word] using old),word_get]
      exact lower_digit det (by exact_mod_cast mp) (by exact_mod_cast np) (by positivity) (by exact_mod_cast old)
    · rw [List.getElem_append_right (by simpa [word] using (Nat.le_of_not_gt old)),word_get]
      simp only [word,List.length_ofFn]
      have inz:n≤ i:=by omega
      have end_:i< m+n:=by simpa [word] using left
      have c:((i-n:ℕ):ℤ)=(i:ℤ)-n:=by exact Nat.cast_sub inz
      conv_lhs => rw [show (i:ℤ)=n+((i-n:ℕ):ℤ) by omega]
      apply right_digit det (by exact_mod_cast mp) (by exact_mod_cast np) (by positivity)
      exact_mod_cast (show i-n< m by omega)
theorem central_increments {α:ℝ} (x:FareyBracket α) (irr:Irrational α)
    {P:ℕ→ℤ} (z:P 0=0) (proper:properBalanced α P (x.m+x.n))
    (bad:¬mechanicalPrefix α P (x.m+x.n)) {h:ℕ} (hp:0 < h) (hl:h+1 < x.m+x.n) :
    P (h+1)-P h=count (x.a+x.b) (x.m+x.n) (h+1)-count (x.a+x.b) (x.m+x.n) h := by
  let L:=x.m+x.n
  have eq (i:ℕ) (ip:0 < i) (cap:i < L) :
      ⌊(i:ℝ)*α⌋=count (x.a+x.b) (x.m+x.n) i:=by
    apply irrational_cut x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np)
      (by simpa using (sub_pos.mp x.up)) (by simpa using (sub_pos.mp x.down))
      (by exact_mod_cast ip) (by exact_mod_cast cap)
  have fi:=eq h hp (by dsimp[L];omega)
  have fj:=eq (h+1) (by omega) hl
  have e:((h+1:ℕ):ℤ)=h+1:=by push_cast;rfl
  rw [e] at fj
  have two:2≤ x.m+x.n:=by have:=x.mp;have:=x.np;omega
  rcases forbidden_prefixes z two proper bad with ⟨_,v⟩|⟨_,v⟩
  · rw [(v h hp (by omega)).1,(v (h+1) (by omega) hl).1,
      FareyBracket.ceil_floor_gap irr hp,FareyBracket.ceil_floor_gap irr (show 0 < h+1 by omega),fi,fj];ring
  · rw [(v h hp (by omega)).1,(v (h+1) (by omega) hl).1,fi,fj]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
end

section
-- RauzyResidueProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
def profile (k L h t:ℤ):ℤ:=(h+t*k)/L
def coincides (k L w h g:ℤ):Prop:=∀t:ℤ,0≤t → t≤w → profile k L h t=profile k L g t
theorem same_residue {a b L:ℤ} (az:0≤a) (al:a<L) (bz:0≤b) (bl:b<L)
    (eq:a≡b [ZMOD L]):a=b:=by simpa only [Int.emod_eq_of_lt az al,Int.emod_eq_of_lt bz bl] using eq.eq
theorem inverse_step {k L m a:ℤ} (det:k*m+1=a*L):k*m≡-1 [ZMOD L]:=by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-a,by linear_combination -det⟩
theorem cancel_step {k L m a s t:ℤ} (det:k*m+1=a*L) (eq:s*k≡t*k [ZMOD L]):
    s≡t [ZMOD L]:=by
  have one:=inverse_step det
  have compare: s*(k*m)≡t*(k*m) [ZMOD L]:=by simpa only [mul_assoc] using eq.mul_right m
  have result:=((one.mul_left s).symm.trans compare).trans (one.mul_left t)
  simpa using result.neg
theorem distinguishes {k L h g c t:ℤ} (lp:0<L) (hc:h<c) (cg:c≤g) (div:L∣c+t*k):
    profile k L h t<profile k L g t:=by
  obtain ⟨q,eq⟩:=div
  have left:h+t*k<q*L:=by linarith only [hc,eq,mul_comm q L]
  have right:q*L≤g+t*k:=by linarith only [cg,eq,mul_comm q L]
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul lp).mpr left) ((Int.le_ediv_iff_mul_le lp).mpr right)
theorem adjacent_same {k L c t:ℤ} (lp:0<L) (miss:¬L∣c+t*k):
    profile k L (c-1) t=profile k L c t:=by
  let z:=c+t*k
  have rem:0<z%L:=lt_of_le_of_ne (Int.emod_nonneg _ lp.ne') (Ne.symm (fun eq=>miss (Int.dvd_of_emod_eq_zero eq)))
  have small:=Int.emod_lt_of_pos z lp
  have eq:z%L+L*(z/L)=z:=by linarith only [Int.mul_ediv_add_emod z L]
  change (c-1+t*k)/L=z/L
  rw [show c-1+t*k=(z%L-1)+L*(z/L) by dsimp [z] at *;linarith only [eq],Int.add_mul_ediv_left _ _ lp.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
theorem cut_at {k L m a:ℤ} (det:k*m+1=a*L) (c:ℤ):
    L∣c+((c*m)%L)*k:=by
  have h:=((Int.mod_modEq (c*m) L).mul_right k).trans (show (c*m)*k≡-c [ZMOD L] by
    simpa only [mul_neg_one,show c*m*k=c*(k*m) by ring] using (inverse_step det).mul_left c)
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h.add_left c)
theorem short_collision {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L) {h g:ℤ}
    (hz:0≤h) (hl:h<L) (gz:0≤g) (gl:g<L) (ord:h<g):
    coincides k L (L-2) h g ↔ h=k-1 ∧ g=k:=by
  have lp:0<L:=kp.trans kl
  constructor
  · intro eq
    have only (c:ℤ) (hc:h<c) (cg:c≤g):c=k:=by
      let t:=(c*m)%L
      have tz:0≤t:=Int.emod_nonneg _ lp.ne'
      have tl:t<L:=Int.emod_lt_of_pos _ lp
      have hit:L∣c+t*k:=cut_at det c
      have last:t=L-1:=by
        by_contra neq
        exact (ne_of_lt (distinguishes lp hc cg hit)) (eq t tz (by omega))
      obtain ⟨q,dq⟩:=hit
      rw [last] at dq
      have congr:c≡k [ZMOD L]:=Int.modEq_iff_dvd.mpr ⟨k-q,by linarith only [dq,show (L-1)*k=L*k-k by ring,show L*(k-q)=L*k-L*q by ring]⟩
      exact same_residue (by omega) (by omega) kp.le kl congr
    have one:=only (h+1) (by omega) (by omega)
    have two:=only g ord le_rfl
    omega
  · rintro ⟨he,ge⟩ t tz tl
    subst h;subst g
    apply adjacent_same lp
    intro hit
    have eq:t*k≡(-1)*k [ZMOD L]:=Int.modEq_iff_dvd.mpr (by
      obtain ⟨q,dq⟩:=hit;exact ⟨-q,by linear_combination -dq⟩)
    have root:=cancel_step det eq
    have last:(-1:ℤ)≡L-1 [ZMOD L]:=Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
    have bad:=same_residue tz (by omega) (by omega) (by omega) (root.trans last)
    omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyLegalFactors
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem lattice_window {k L:ℤ} (lp:0<L) {P:ℕ→ℤ} {w:ℕ} (start:P 0=0)
    (spread:∀ i≤w,∀ j≤w,(L*P i-i*k)-(L*P j-j*k)<L):
    ∃h:ℤ,0≤h ∧ h<L ∧ ∀t≤w,profile k L h t=P t:=by
  let S:=Finset.range (w+1)
  let D:=fun t:ℕ=>L*P t-(t:ℤ)*k
  have mem (t:ℕ):t∈S ↔ t≤w:=by simp [S,Nat.lt_succ_iff]
  have zero:0∈S:=(mem 0).mpr (by omega)
  obtain ⟨u,hu,top⟩:=S.exists_max_image D ⟨0,zero⟩
  have d0:D 0=0:=by simp [D,start]
  have pos:0≤D u:=by simpa only [d0] using top 0 zero
  have small:D u<L:=by
    have e:=spread u ((mem u).mp hu) 0 (by omega)
    simpa only [start,mul_zero,Nat.cast_zero,zero_mul,sub_self,sub_zero] using e
  refine ⟨D u,pos,small,?_⟩
  intro t ht
  have lower:=top t ((mem t).mpr ht)
  have upper:=spread u ((mem u).mp hu) t ht
  unfold profile
  apply (Int.ediv_eq_iff_of_pos lp).mpr
  dsimp [D] at *
  constructor <;> linarith only [lower,upper,mul_comm L (P t)]
theorem positive_remainder {k L m a:ℤ} (lp:0<L) (det:k*m+1=a*L) {h:ℤ} (hp:0<h) (hl:h<L):
    0<(h*k)%L:=by
  apply lt_of_le_of_ne (Int.emod_nonneg _ lp.ne')
  intro eq
  have congr:h*k≡0*k [ZMOD L]:=by
    change (h*k)%L=(0*k)%L
    simpa only [zero_mul,Int.zero_emod] using eq.symm
  have e:=(cancel_step det congr).eq
  rw [Int.emod_eq_of_lt hp.le hl,Int.zero_emod] at e
  omega
theorem legal_factor {α:ℝ} (x:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n))
    (b w:ℕ) (wl:w<x.m+x.n):
    ∃h:ℤ,0≤h ∧ h<(x.m+x.n:ℕ) ∧ ∀t≤w,profile (x.a+x.b) (x.m+x.n:ℕ) h t=subcounts Q b t:=by
  let L:ℤ:=(x.m:ℤ)+x.n
  let k:=x.a+x.b
  have lp:0<L:=by dsimp[L];have:=x.mp;omega
  have det:k*(x.m:ℤ)+1=x.a*L:=by dsimp [k,L];linear_combination -x.det
  let P:=subcounts Q b
  let D:=fun h:ℕ=>L*P h-(h:ℤ)*k
  have z:P 0=0:=by simp [P,subcounts]
  have tight (i j:ℕ) (ij:i<j) (jw:j≤w): -L<D j-D i ∧ D j-D i<L:=by
    let t:=j-i
    have tp:0<t:=by dsimp[t];omega
    have short:t<x.m+x.n:=by dsimp[t];omega
    have T:0<(t:ℤ):=by exact_mod_cast tp
    have tl:(t:ℤ)<L:=by dsimp [L];exact_mod_cast short
    have rem:=positive_remainder lp det T tl
    have lim:=Int.emod_lt_of_pos ((t:ℤ)*k) lp
    have decomp:=Int.mul_ediv_add_emod ((t:ℤ)*k) L
    obtain ⟨low,high⟩:=legal (b+i) t tp short
    have floor:⌊(t:ℝ)*α⌋=(t:ℤ)*k/L:=by
      simpa [k,L,Christoffel.count] using Christoffel.irrational_cut (α:=α) x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np)
        (by simpa using (sub_pos.mp x.up)) (by simpa using (sub_pos.mp x.down)) T tl
    rw [FareyBracket.ceil_floor_gap irr tp,floor] at high
    rw [floor] at low
    have add:=subcounts_join Q b i t
    have sum:i+t=j:=by dsimp[t];omega
    rw [sum] at add
    have cast:(i:ℤ)+t=j:=by exact_mod_cast sum
    have lo:=mul_le_mul_of_nonneg_left low lp.le
    have hi:=mul_le_mul_of_nonneg_left high lp.le
    dsimp only [D,P]
    constructor <;> nlinarith only [rem,lim,decomp,lo,hi,congrArg (fun v:ℤ=>L*v) add,congrArg (fun v:ℤ=>v*k) cast]
  have span (i:ℕ) (iw:i≤w) (j:ℕ) (jw:j≤w):D i-D j<L:=by
    rcases lt_trichotomy i j with a|a|a
    · linarith only [(tight i j a jw).1]
    · simp [a,lp]
    · exact (tight j i a iw).2
  simpa only [Nat.cast_add,L,k] using lattice_window (k:=k) lp z span
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyFareyReturns
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
def phase (k L h t:ℤ):ℤ:=(h+t*k)%L
def central (k h:ℤ):Prop:=h=k-1 ∨ h=k
theorem geometric_collision {k L m a h g:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    (hz:0≤h) (hl:h<L) (gz:0≤g) (gl:g<L):
    coincides k L (L-2) h g ↔ h=g ∨ central k h ∧ central k g:=by
  rcases lt_trichotomy h g with ord|eq|ord
  · rw [short_collision kp kl det hz hl gz gl ord]
    unfold central;omega
  · subst g;simp [coincides]
  · have flip:coincides k L (L-2) h g ↔ coincides k L (L-2) g h:=
      ⟨fun e t z l=>(e t z l).symm,fun e t z l=>(e t z l).symm⟩
    rw [flip,short_collision kp kl det gz gl hz hl ord]
    unfold central;omega
theorem phase_eq {k L m a h t u:ℤ} (det:k*m+1=a*L):
    phase k L h t=phase k L h u ↔ t≡u [ZMOD L]:=by
  constructor
  · intro eq;exact cancel_step det (Int.ModEq.add_left_cancel' h eq)
  · intro eq;exact ((eq.mul_right k).add_left h).eq
theorem phase_chain (k L h t u:ℤ):phase k L (phase k L h t) u=phase k L h (t+u):=by
  unfold phase
  have eq:((h+t*k)%L+u*k)≡h+t*k+u*k [ZMOD L]:=(Int.mod_modEq _ _).add_right _
  simpa only [add_mul,add_assoc] using eq.eq
theorem two_return_times {k L m a:ℤ} (kp:0<k) (kl:k<L) (mp:0 < m) (ml:m < L) (det:k*m+1=a*L):
    (∀t:ℤ,0≤t → t<L → (central k (phase k L k t) ↔ t=0 ∨ t=m)) ∧
    (∀t:ℤ,0≤t → t<L → (central k (phase k L (k-1) t) ↔ t=0 ∨ t=L-m)):=by
  have lp:=kp.trans kl
  have kp0:0≤k-1:=by omega
  have kpl:k-1<L:=by omega
  have upper:phase k L k m=k-1:=by
    have e:=((inverse_step det).add_left k).eq
    change (k+m*k)%L=k-1
    rw [mul_comm m k,e,show k+ -1=k-1 by ring,Int.emod_eq_of_lt kp0 kpl]
  have lower:phase k L (k-1) (L-m)=k:=by
    have eq:(k-1+(L-m)*k)≡k [ZMOD L]:=by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨a-k,by linear_combination det⟩
    simpa only [phase,Int.emod_eq_of_lt kp.le kl] using eq.eq
  have first:phase k L k 0=k:=by simp [phase,Int.emod_eq_of_lt kp.le kl]
  have second:phase k L (k-1) 0=k-1:=by simp [phase,Int.emod_eq_of_lt kp0 kpl]
  have uniq {h t u:ℤ} (tz:0≤t) (tl:t<L) (uz:0≤u) (ul:u<L):
      phase k L h t=phase k L h u ↔ t=u:=by
    rw [phase_eq det]
    exact ⟨fun e=>by simpa only [Int.emod_eq_of_lt tz tl,Int.emod_eq_of_lt uz ul] using e.eq,fun e=>e ▸ Int.ModEq.refl _⟩
  constructor
  · intro t tz tl
    change (phase k L k t=k-1 ∨ phase k L k t=k) ↔ _
    have a1:phase k L k t=k-1 ↔ t=m:=by simpa only [upper] using uniq (h:=k) tz tl mp.le ml
    have a2:phase k L k t=k ↔ t=0:=by simpa only [first] using uniq (h:=k) tz tl (by omega : (0:ℤ)≤0) lp
    rw [a1,a2,or_comm]
  · intro t tz tl
    change (phase k L (k-1) t=k-1 ∨ phase k L (k-1) t=k) ↔ _
    have a1:phase k L (k-1) t=k-1 ↔ t=0:=by simpa only [second] using uniq (h:=k-1) tz tl (by omega : (0:ℤ)≤0) lp
    have a2:phase k L (k-1) t=k ↔ t=L-m:=by simpa only [lower] using uniq (h:=k-1) (u:=L-m) tz tl (by omega) (by omega)
    rw [a1,a2]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyLegalWalk
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem shifted_profile {k L h t:ℤ} (lp:0<L):
    profile k L (phase k L h 1) t=profile k L h (t+1)-profile k L h 1:=by
  let q:=(h+k)/L
  have decomp:=Int.mul_ediv_add_emod (h+k) L
  have eq:h+(t+1)*k=((h+k)%L+t*k)+L*q:=by dsimp [q];linear_combination -decomp
  unfold phase profile
  simp only [one_mul,eq,Int.add_mul_ediv_left _ _ lp.ne']
  dsimp [q];ring
def Walk (k L:ℤ) (H:ℕ→ℤ):Prop:=∀t:ℕ,
    0≤H t ∧ H t<L ∧ coincides k L (L-2) (phase k L (H t) 1) (H (t+1))
theorem legal_walk {α:ℝ} (x:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n)):
    ∃H:ℕ→ℤ,Walk (x.a+x.b) (x.m+x.n:ℕ) H ∧
      ∀b t:ℕ,t<x.m+x.n → profile (x.a+x.b) (x.m+x.n:ℕ) (H b) t=subcounts Q b t:=by
  let L:=x.m+x.n
  have two:2≤L:=by dsimp [L];have:=x.mp;have:=x.np;omega
  have each (b:ℕ):∃h:ℤ,0≤h ∧ h<(L:ℤ) ∧ ∀t<L,profile (x.a+x.b) L h t=subcounts Q b t:=by
    obtain ⟨h,hz,hl,match_⟩:=legal_factor x irr legal b (L-1) (by omega : L-1<L)
    exact ⟨h,hz,hl,fun t ht=>match_ _ (by omega)⟩
  choose H hz hl same using each
  refine ⟨H,fun b=>⟨hz b,hl b,?_⟩,same⟩
  intro t tz fit
  let u:=t.toNat
  have val:(u:ℤ)=t:=Int.toNat_of_nonneg tz
  have ul:u+1<L:=by omega
  have one:=same b 1 (by omega)
  norm_num only [Nat.cast_one] at one
  have after:=same b (u+1) ul
  have before:=same (b+1) u (by omega)
  rw [←val,shifted_profile (by exact_mod_cast (by omega : 0<L))]
  rw [show (u:ℤ)+1=((u+1:ℕ):ℤ) by push_cast;rfl,after,one,before]
  have join:=subcounts_join Q b 1 u
  rw [Nat.add_comm 1 u] at join
  omega
theorem continuation {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L) {H:ℕ→ℤ} (walk:Walk k L H) (t:ℕ):
    phase k L (H t) 1=H (t+1) ∨ central k (phase k L (H t) 1) ∧ central k (H (t+1)):=by
  have lp:=kp.trans kl
  exact (geometric_collision kp kl det (Int.emod_nonneg _ lp.ne') (Int.emod_lt_of_pos _ lp) (walk _).1 (walk _).2.1).mp (walk t).2.2
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyReturnWalks
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem forced_until {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {b u:ℕ}
    (away:∀j:ℕ,0<j → j≤u → ¬central k (phase k L (H b) j)):
    H (b+u)=phase k L (H b) u:=by
  induction u with
  | zero=>simp [phase,Int.emod_eq_of_lt (walk b).1 (walk b).2.1]
  | succ u ih=>
    have previous:=ih (fun j jp ju=>away j jp (by omega))
    have step:=continuation kp kl det walk (b+u)
    rw [previous,phase_chain] at step
    have neq:=away (u+1) (by omega) le_rfl
    push_cast at neq ⊢
    rw [Nat.add_assoc] at step
    exact step.elim Eq.symm (fun both=>False.elim (neq both.1))
theorem first_visit {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ):
    ∃j:ℕ,(j:ℤ)<L ∧ central k (H (b+j)):=by
  let h:=H b
  let t:=((h-k)*m)%L
  have lp:=kp.trans kl
  have tz:0≤t:=Int.emod_nonneg _ lp.ne'
  have tl:t<L:=Int.emod_lt_of_pos _ lp
  have eq:phase k L h t=k:=by
    have e:L∣(h-k)+t*k:=by
      apply Int.modEq_zero_iff_dvd.mp
      have mod:=(((Int.mod_modEq ((h-k)*m) L).mul_right k).trans (show ((h-k)*m)*k≡-(h-k) [ZMOD L] by
        simpa only [mul_neg_one,show (h-k)*m*k=(h-k)*(k*m) by ring] using (inverse_step det).mul_left (h-k))).add_left (h-k)
      simpa only [add_neg_cancel] using mod
    have same:h+t*k≡k [ZMOD L]:=Int.modEq_iff_dvd.mpr (by obtain ⟨q,e⟩:=e;exact ⟨-q,by linear_combination -e⟩)
    simpa only [phase,Int.emod_eq_of_lt kp.le kl] using same.eq
  by_contra! none
  have track (i:ℕ) (il:(i:ℤ)<L):H (b+i)=phase k L h i:=by
    induction i with
    | zero=>simp [phase,h,Int.emod_eq_of_lt (walk b).1 (walk b).2.1]
    | succ i ih=>
      have step:=continuation kp kl det walk (b+i)
      rw [ih (by omega),phase_chain,Nat.add_assoc] at step
      exact step.elim Eq.symm (fun both=>False.elim (none (i+1) il both.2))
  have val:(t.toNat:ℤ)=t:=Int.toNat_of_nonneg tz
  have inside:(t.toNat:ℤ)<L:=val ▸ tl
  have at_:=track t.toNat inside
  rw [val,eq] at at_
  exact none _ inside (Or.inr at_)
theorem next_visit {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {b r:ℕ} (rp:0<r)
    (path:∀j:ℕ,0<j → j<r → ¬central k (phase k L (H b) j))
    (end_:central k (phase k L (H b) r)):
    central k (H (b+r)) ∧ ∀j:ℕ,0<j → j<r → ¬central k (H (b+j)):=by
  refine ⟨?_,fun j jp jr=>?_⟩
  · obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero rp.ne'
    have prev:=forced_until kp kl det walk (b:=b) (u:=u) (fun j jp ju=>path j jp (by omega))
    have step:=continuation kp kl det walk (b+u)
    rw [prev,phase_chain,Nat.add_assoc] at step
    push_cast at end_
    exact step.elim (fun eq=>eq ▸ end_) And.right
  · rw [forced_until kp kl det walk (b:=b) (u:=j) (fun i ip ij=>path i ip (by omega))]
    exact path j jp jr
theorem exact_return_walk {k L a:ℤ} {m n:ℕ} (kp:0<k) (kl:k<L) (mp:0 < m) (np:0 < n)
    (len:L=(m:ℤ)+n) (det:k*(m:ℤ)+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ) (start:central k (H b)):
    ∃r:ℕ,(H b=k ∧ r=m ∨ H b=k-1 ∧ r=n) ∧ central k (H (b+r)) ∧
      ∀j:ℕ,0<j → j<r → ¬central k (H (b+j)):=by
  obtain ⟨left,right⟩:=two_return_times kp kl (by exact_mod_cast mp) (by omega) det
  rcases start with at_|at_
  · refine ⟨n,Or.inr ⟨at_,rfl⟩,next_visit kp kl det walk np ?_ ?_⟩
    · intro j jp jl
      rw [at_,right j (by positivity) (by omega)]
      omega
    · rw [at_,right n (by positivity) (by omega)]
      omega
  · refine ⟨m,Or.inl ⟨at_,rfl⟩,next_visit kp kl det walk mp ?_ ?_⟩
    · intro j jp jl
      rw [at_,left j (by positivity) (by omega)]
      omega
    · rw [at_,left m (by positivity) (by omega)]
      omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyBoundarySymbols
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
def increment (Q:ℕ→ℤ) (b:ℕ):ℤ:=Q (b+1)-Q b
theorem late_symbol {k L:ℤ} (kp:0<k) (kl:k<L):
    profile k L k (L-1)-profile k L k (L-2)=1 ∧
    profile k L (k-1) (L-1)-profile k L (k-1) (L-2)=0:=by
  have lp:=kp.trans kl
  have a:profile k L k (L-1)=k:=by
    unfold profile;rw [show k+(L-1)*k=k*L by ring,Int.mul_ediv_cancel _ lp.ne']
  have b:profile k L k (L-2)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [kp,kl]
  have c:profile k L (k-1) (L-1)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [lp]
  have d:profile k L (k-1) (L-2)=k-1:=by
    unfold profile;apply (Int.ediv_eq_iff_of_pos lp).mpr
    constructor <;> nlinarith only [kp,kl]
  rw [a,b,c,d];omega
theorem same_coding {k:ℤ} {L z:ℕ} {Q:ℕ→ℤ} {h:ℤ} (two:2≤L)
    (word:∀t<L,profile k L h t=subcounts Q z t):
    increment Q (z+(L-2))=profile k L h ((L:ℤ)-1)-profile k L h ((L:ℤ)-2):=by
  have top:=word (L-1) (by omega)
  have bot:=word (L-2) (by omega)
  rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one] at top
  rw [Nat.cast_sub two,Nat.cast_ofNat] at bot
  rw [top,bot];unfold subcounts increment
  rw [show z+(L-2)+1=z+(L-1) by omega]
  ring
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyRepeatCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
def zeroPrefix (s:ℕ→Bool):ℕ→ℤ
  | 0=>0
  | t+1=>zeroPrefix s t+if s t then 0 else 1
theorem zero_delta (s:ℕ→Bool) (b j:ℕ):
    subcounts (zeroPrefix s) b (j+1)-subcounts (zeroPrefix s) b j=if s (b+j) then 0 else 1:=by
  unfold subcounts;rw [←Nat.add_assoc,zeroPrefix];ring
theorem same_digit {s:ℕ→Bool} {a b j:ℕ}
    (old:subcounts (zeroPrefix s) a j=subcounts (zeroPrefix s) b j)
    (next:subcounts (zeroPrefix s) a (j+1)=subcounts (zeroPrefix s) b (j+1)):
    s (a+j)=s (b+j):=by
  have e:=congrArg₂ (fun x y:ℤ=>x-y) next old
  change subcounts (zeroPrefix s) a (j+1)-subcounts (zeroPrefix s) a j=subcounts (zeroPrefix s) b (j+1)-subcounts (zeroPrefix s) b j at e
  rw [zero_delta,zero_delta] at e
  cases l:s (a+j) <;> cases r:s (b+j) <;> simp_all
theorem same_state_digit {s:ℕ→Bool} {H:ℕ→ℤ} {L:ℕ} {k:ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix s) b t)
    {a b j:ℕ} (eq:H a=H b) (bound:j+1<L):s (a+j)=s (b+j):=by
  apply same_digit <;> rw [←read_ a _ (by omega),←read_ b _ (by omega),eq]
theorem block_of_agreement {s:ℕ→Bool} {a b n:ℕ} (eq:∀j<n,s (a+j)=s (b+j)):
    block s a n=block s b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [block.eq_2,block.eq_2,ih (fun j h=>eq _ (by omega)),eq n (by omega)]
theorem repeated_return_blocks {s:ℕ→Bool} {H:ℕ→ℤ} {L:ℕ} {k:ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix s) b t)
    {b q N:ℕ} (qp:0<q) (ql:q<L) (copies:∀i≤N,H (b+i*q)=H b):
    block s b (N*q)=block s (b+q) (N*q):=by
  apply block_of_agreement
  intro t small
  let i:=t/q
  let j:=t%q
  have il:i<N:=(Nat.div_lt_iff_lt_mul qp).mpr small
  have jl:j<q:=Nat.mod_lt _ qp
  have parts:j+i*q=t:=by dsimp[i,j];rw [Nat.mul_comm _ q];exact Nat.mod_add_div _ _
  have eq:(H (b+i*q))=H (b+(i+1)*q):=(copies i il.le).trans (copies (i+1) (by omega)).symm
  have symb:=same_state_digit read_ eq (j:=j) (by omega)
  rwa [show b+i*q+j=b+t by omega,show b+(i+1)*q+j=b+q+t by rw [Nat.add_mul,Nat.one_mul];omega] at symb
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- SturmianContactCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
theorem transfer_block {s w : ℕ → Bool} {T N : ℕ}
    (agree : ∀ i : ℕ, i < N → s (T+i)=w i) (a L : ℕ) (fit : a+L ≤ N) :
    block s (T+a) L=block w a L := by
  induction L with
  | zero=>rfl
  | succ L ih=>
    rw [block.eq_2,block.eq_2,ih (by omega),Nat.add_assoc,agree _ (by omega)]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
def digitsMatrix (s:ℕ→Bool) (m:ℕ):ℕ→Word
  | 0=>Jump.unit
  | t+1=>(digitsMatrix s m t).merge (if s (m+t) then rbit else lbit)
theorem matrix_fits {x:ℝ} (xp:0 ≤ x) (m n:ℕ):
    (digitsMatrix (bit x) m n).act (mesh m (address x m))=mesh (m+n) (address x (m+n)):=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit,Word.act]
  | succ n ih=>
    rw [digitsMatrix,MinkowskiSeparation.Jump.composition,ih,←Nat.add_assoc,address_succ xp (m+n)]
    cases h:bit x (m+n)
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left]
      simp [Word.act,lbit,Box.left,Nat.mul_comm 2]
    · simp only [if_true,mesh_right]
      simp [Word.act,rbit,Box.right,Nat.mul_comm 2]
theorem matrix_scale (s:ℕ→Bool) (m n:ℕ):
    0 < (digitsMatrix s m n).a ∧ (digitsMatrix s m n).m=2^n:=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit]
  | succ n ih=>
    rw [digitsMatrix];cases h:s (m+n) <;> simp [Word.merge,lbit,rbit,ih.2,pow_succ] <;> omega
noncomputable def factor (w:Word) (u:ℝ):ℝ:=w.a+w.c*u
noncomputable def numer (w:Word) (u:ℝ):ℝ:=w.b+w.d*u
theorem param_transport {s:Box} {w:Word} {x u:ℝ} (u0:0 ≤ u) (bp:0 < (w.act s).b)
    (interior:0 < (s.c:ℝ)-s.d*x) (hit:ray (w.act s) u=x):
    factor w u*param s x=numer w u:=by
  have den:0 < ((w.act s).b:ℝ)*1+(w.act s).d*u:=by positivity
  have id:=(div_eq_iff den.ne').mp hit
  dsimp only [Word.act] at id
  push_cast at id
  unfold param factor numer
  rw [←mul_div_assoc]
  apply (div_eq_iff interior.ne').mpr
  linarith only [id]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ContactSecantOrder
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
open scoped Topology
def SecantSupport (F:ℝ→ℝ) (s:Box) (z:ℝ):Prop:=∀ r:ℝ,0 ≤ r →
    F r-F z ≤ ((s.m:ℝ)/(weight s r*weight s z))*(r-z)
theorem secant_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z:ℝ} (pos:0 ≤ z)
    (equal:f (ray s z)=ray s z) (below:∀ r:ℝ,0 ≤ r → f (ray s r) ≤ ray s r):
    SecantSupport (ordinate f) s z:=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (t:ℝ) (p:0 ≤ t):(s.m:ℝ)*f (ray s t)=s.j+ordinate f t:=
    Chart.reach_conjugacy reach f hf 1 t (by norm_num) p (by linarith)
  have L:=value r rp
  have R:=value z pos
  rw [equal] at R
  have top:=mul_le_mul_of_nonneg_left (below r rp) (Nat.cast_nonneg (α:=ℝ) s.m)
  have exact_:ordinate f r-ordinate f z ≤ s.m*(ray s r-ray s z):=by linarith only [L,R,top]
  rw [ray_difference det wr.ne' wz.ne'] at exact_
  convert exact_ using 1 <;> ring
theorem secant_order {F:ℝ→ℝ} {s t:Box} {z u:ℝ} (zp:0 ≤ z) (up:0 ≤ u) (first:SecantSupport F s z)
    (last:SecantSupport F t u) (strict:(t.m:ℝ)/(weight t z*weight t u) < (s.m:ℝ)/(weight s z*weight s u)):
    z ≤ u:=by
  by_contra! reversed
  have a:=first u up
  have b:=last z zp
  rw [mul_comm (weight s u)] at a
  have cmp:=mul_lt_mul_of_pos_right strict (sub_pos.mpr reversed)
  linarith only [a,b,cmp]
theorem eventual_secants {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m);let z:=param s x
      0 < z ∧ ray s z=x ∧ SecantSupport (ordinate f) s z:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late
  let i:=address x m
  let s:=mesh m i
  obtain ⟨fit,L,R⟩:=fixed_interior hf unit fx nd m
  have bp:0 < s.b:=positive m i
  have ep:0 < s.d:=positive m (i+1)
  have det:=oriented m i fit
  obtain ⟨zp,atX⟩:=param_at_point (s:=s) bp ep L R
  refine ⟨zp,atX,secant_chart hf ⟨m,i,fit,rfl⟩ det bp zp.le (by rw [atX,fx]) ?_⟩
  intro r rp
  obtain ⟨p,q⟩:=ray_in_box bp ep det rp
  change point m i ≤ ray s r at p
  change ray s r ≤ point m (i+1) at q
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ) ≤ m:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  change point m i < x at L
  change x < point m (i+1) at R
  have near:ray s r∈Metric.ball x δ:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [p,q,L,R,width,small]
  have v:=ball near
  change f (ray s r)-ray s r ≤ f x-x at v
  linarith only [v,fx]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ContactTailScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def suffixValue (x:ℝ) (n:ℕ):ℝ:=(2:ℝ)^n*x-address x n
theorem ordinate_increasing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    MonotoneOn (ordinate f) (Ici 0):=by
  intro a ha b hb ab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have fit (x:ℝ) (h:0 ≤ x):x/(1+x)∈Icc (0:ℝ) 1:=
    ⟨div_nonneg h (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  apply Orbit.increasing hf (fit a ha) (fit b hb)
  apply (div_le_div_iff₀ (by linarith : 0 < 1+a) (by linarith : 0 < 1+b)).mpr
  nlinarith only [ab]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- UpperSupportTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem suffix_shift {y : ℝ} (yp : 0 ≤ y) (m n : ℕ) :
    address (suffixValue y m) n=block (bit y) m n := by
  have s0:0 ≤ suffixValue y m:=sub_nonneg.mpr (cell_address yp m).1
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) s0)).mpr
  obtain ⟨l,r⟩:=cell_address yp (m+n)
  rw [block_address yp,pow_add] at l r
  push_cast at l r
  unfold suffixValue
  constructor <;> linarith only [l,r]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- FrickeReturnIdentity
namespace MinkowskiSeparation.ReturnGap
theorem fricke_twist {A B τ:ℝ} (a:3 ≤ A) (b:3 ≤ B) (large:max A B ≤ τ)
    (fricke:(A+1/A)^2+(B+1/B)^2+τ^2-(A+1/A)*(B+1/B)*τ=5):
    let h:=τ-A*B-1/(A*B)
    0 < h ∧ h*((A-1/A)*(B-1/B)+h)=1:=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  let h:=τ-A*B-1/(A*B)
  have eq:h*((A-1/A)*(B-1/B)+h)=1:=by
    dsimp [h]
    field_simp [ap.ne',bp.ne'] at fricke ⊢
    linarith only [fricke]
  have de:(A-1/A)*(B-1/B)+h=τ-A/B-B/A:=by
    dsimp [h];field_simp [ap.ne',bp.ne'];ring
  have pos:0 < τ-A/B-B/A:=by
    rcases le_total A B with ab|ba
    · have m: A/B ≤ 1:=(div_le_one bp).mpr ab
      have n:B/A ≤ B/3:=div_le_div_of_nonneg_left bp.le (by norm_num) a
      linarith only [(le_max_right A B).trans large,b,m,n]
    · have m:B/A ≤ 1:=(div_le_one ap).mpr ba
      have n:A/B ≤ A/3:=div_le_div_of_nonneg_left ap.le (by norm_num) b
      linarith only [(le_max_left A B).trans large,a,m,n]
  refine ⟨?_,eq⟩
  have good:0 < h*((A-1/A)*(B-1/B)+h):=by rw [eq];norm_num
  exact (mul_pos_iff_of_pos_right (de ▸ pos)).mp good
end MinkowskiSeparation.ReturnGap
end

section
-- ReturnEigenrays
namespace MinkowskiSeparation.ReturnGap
open Matrix
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec:=Fin 2→ℝ
noncomputable def eval (M:Mat) (r s:Vec):ℝ:=r ⬝ᵥ (M *ᵥ s)
theorem polar (M N:Mat) (r s:Vec):
    eval (M*N) r s+eval (N*M) r s=
      M.trace*eval N r s+N.trace*eval M r s+((M*N).trace-M.trace*N.trace)*(r ⬝ᵥ s):=by
  simp only [eval,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring
theorem left_eval {M N:Mat} {r:Vec} {A:ℝ} (ev:r ᵥ* M=A • r) (s:Vec):
    eval (M*N) r s=A*eval N r s:=by
  unfold eval
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec r M,ev,smul_dotProduct,smul_eq_mul]
theorem right_eval {M N:Mat} {s:Vec} {B:ℝ} (ev:N *ᵥ s=B • s) (r:Vec):
    eval (M*N) r s=B*eval M r s:=by
  unfold eval
  rw [←Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
theorem left_value {M:Mat} {r:Vec} {A:ℝ} (ev:r ᵥ* M=A • r) (s:Vec):
    eval M r s=A*(r ⬝ᵥ s):=by rw [eval,Matrix.dotProduct_mulVec,ev,smul_dotProduct,smul_eq_mul]
theorem right_value {N:Mat} {s:Vec} {B:ℝ} (ev:N *ᵥ s=B • s) (r:Vec):
    eval N r s=B*(r ⬝ᵥ s):=by rw [eval,ev,dotProduct_smul,smul_eq_mul]
theorem mixed_corners {M N:Mat} {A B:ℝ} {r s t u:Vec}
    (lr:r ᵥ* M=A • r) (rt:M *ᵥ t=A • t) (ls:s ᵥ* N=B • s) (ru:N *ᵥ u=B • u)
    (trM:M.trace=A+1/A) (trN:N.trace=B+1/B) (a:3 ≤ A) (b:3 ≤ B):
    let K:=A*B
    let h:=(M*N).trace-K-1/K
    eval (M*N) r u=K*(r ⬝ᵥ u) ∧ eval (M*N) s t=(K+h)*(s ⬝ᵥ t) ∧
      eval (M*N) r t=(K+A/(A-1/A)*h)*(r ⬝ᵥ t) ∧
      eval (M*N) s u=(K+B/(B-1/B)*h)*(s ⬝ᵥ u):=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  have pa:0 < A-1/A:=by have h:1/A ≤ 1:=(div_le_one ap).mpr (by linarith);linarith
  have pb:0 < B-1/B:=by have h:1/B ≤ 1:=(div_le_one bp).mpr (by linarith);linarith
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [left_eval lr,right_value ru];ring
  · have id:=polar M N s t
    rw [left_eval ls,right_value rt,left_value ls,trM,trN] at id
    field_simp [ap.ne',bp.ne'] at id ⊢
    linarith only [id]
  · have id:=polar M N r t
    rw [left_eval lr,right_eval rt,right_value rt,trM,trN] at id
    rw [left_eval lr]
    have y:(A-1/A)*eval N r t=((M*N).trace-(B+1/B)/A)*(r ⬝ᵥ t):=by
      field_simp [ap.ne',bp.ne'] at id ⊢
      linarith only [id]
    have algebra:A*((M*N).trace-(B+1/B)/A)=(A*B+A/(A-1/A)*((M*N).trace-A*B-1/(A*B)))*(A-1/A):=by
      rw [add_mul,mul_right_comm (A/(A-1/A)),div_mul_cancel₀ _ pa.ne']
      field_simp [ap.ne',bp.ne'];ring
    apply (mul_left_cancel₀ pa.ne')
    linear_combination A*y+(r ⬝ᵥ t)*algebra
  · have id:=polar M N s u
    rw [right_eval ru,left_eval ls,right_value ru,trM,trN] at id
    rw [right_eval ru]
    have y:(B-1/B)*eval M s u=((M*N).trace-(A+1/A)/B)*(s ⬝ᵥ u):=by
      field_simp [ap.ne',bp.ne'] at id ⊢
      linarith only [id]
    have algebra:B*((M*N).trace-(A+1/A)/B)=(A*B+B/(B-1/B)*((M*N).trace-A*B-1/(A*B)))*(B-1/B):=by
      rw [add_mul,mul_right_comm (B/(B-1/B)),div_mul_cancel₀ _ pb.ne']
      field_simp [ap.ne',bp.ne'];ring
    apply (mul_left_cancel₀ pb.ne')
    linear_combination B*y+(s ⬝ᵥ u)*algebra
end MinkowskiSeparation.ReturnGap
end

section
-- ReturnConeDirection
namespace MinkowskiSeparation.ReturnGap
open Matrix Set
noncomputable def blend (x y:Vec) (a b:ℝ):Vec:=a • x+b • y
theorem eval_blend (M:Mat) (r s t u:Vec) (a b c d:ℝ):
    eval M (blend r s a b) (blend t u c d)=a*c*eval M r t+a*d*eval M r u+b*c*eval M s t+b*d*eval M s u:=by
  simp only [eval,blend,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
theorem product_blend (r s t u:Vec) (a b c d:ℝ):
    (blend r s a b ⬝ᵥ blend t u c d)=a*c*(r ⬝ᵥ t)+a*d*(r ⬝ᵥ u)+b*c*(s ⬝ᵥ t)+b*d*(s ⬝ᵥ u):=by
  simp only [blend,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring
theorem rate_in_cone {M N:Mat} {A B:ℝ} {r s t u:Vec}
    (lr:r ᵥ* M=A • r) (rt:M *ᵥ t=A • t) (ls:s ᵥ* N=B • s) (ru:N *ᵥ u=B • u)
    (trM:M.trace=A+1/A) (trN:N.trace=B+1/B) (a:3 ≤ A) (b:3 ≤ B)
    (fricke:M.trace^2+N.trace^2+(M*N).trace^2-M.trace*N.trace*(M*N).trace=5)
    (large:max A B ≤ (M*N).trace) (rt0:0 ≤ r ⬝ᵥ t) (ru0:0 ≤ r ⬝ᵥ u) (st0:0 ≤ s ⬝ᵥ t) (su0:0 ≤ s ⬝ᵥ u)
    {a0 a1 b0 b1:ℝ} (x0:0 ≤ a0) (x1:0 ≤ a1) (y0:0 ≤ b0) (y1:0 ≤ b1)
    (positive:0 < blend r s a0 a1 ⬝ᵥ blend t u b0 b1):
    let K:=A*B;let h:=(M*N).trace-K-1/K
    eval (M*N) (blend r s a0 a1) (blend t u b0 b1)/(blend r s a0 a1 ⬝ᵥ blend t u b0 b1)
      ∈ Icc K (K+max (A/(A-1/A)) (B/(B-1/B))*h):=by
  rw [trM,trN] at fricke
  obtain ⟨hp,_⟩:=fricke_twist a b large fricke
  let h:=(M*N).trace-A*B-1/(A*B)
  let K:=A*B
  let F:=max (A/(A-1/A)) (B/(B-1/B))
  have term (X:ℝ) (big:3 ≤ X):1 ≤ X/(X-1/X):=by
    have pos:0 < X:=by linarith
    have small:1/X ≤ 1:=(div_le_one pos).mpr (by linarith)
    apply (le_div_iff₀ (by linarith : 0 < X-1/X)).mpr
    linarith only [one_div_pos.mpr pos]
  have f1:1 ≤ F:=(term A a).trans (le_max_left ..)
  obtain ⟨g0,g1,gA,gB⟩:=mixed_corners lr rt ls ru trM trN a b
  have W (E v:ℝ) (ep:0 ≤ E) (lo:0 ≤ v) (hi:v ≤ F):K*E ≤ (K+v*h)*E ∧ (K+v*h)*E ≤ (K+F*h)*E:=by
    have p:0 ≤ h:=hp.le
    constructor <;> apply mul_le_mul_of_nonneg_right _ ep
    · linarith only [mul_nonneg lo p]
    · linarith only [mul_le_mul_of_nonneg_right hi p]
  have g (coef v w:ℝ) (cp:0 ≤ coef) (both:K*w ≤ v ∧ v ≤ (K+F*h)*w):
      K*(coef*w) ≤ coef*v ∧ coef*v ≤ (K+F*h)*(coef*w):=by
    constructor <;> first
      | linarith only [mul_le_mul_of_nonneg_left both.1 cp]
      | linarith only [mul_le_mul_of_nonneg_left both.2 cp]
  have aa:=g (a0*b0) _ _ (mul_nonneg x0 y0) (W _ _ rt0 (by linarith [term A a]) (le_max_left ..))
  have ab:=g (a0*b1) _ _ (mul_nonneg x0 y1) (W _ 0 ru0 le_rfl (by linarith))
  have ba:=g (a1*b0) _ _ (mul_nonneg x1 y0) (W _ 1 st0 (by norm_num) f1)
  have bb:=g (a1*b1) _ _ (mul_nonneg x1 y1) (W _ _ su0 (by linarith [term B b]) (le_max_right ..))
  change K ≤ _/_ ∧ _/_ ≤ K+F*h
  constructor
  · apply (le_div_iff₀ positive).mpr
    rw [eval_blend,product_blend,g0,g1,gA,gB]
    dsimp [K,F,h] at *
    linarith only [aa.1,ab.1,ba.1,bb.1]
  · apply (div_le_iff₀ positive).mpr
    rw [eval_blend,product_blend,g0,g1,gA,gB]
    dsimp [K,F,h] at *
    linarith only [aa.2,ab.2,ba.2,bb.2]
end MinkowskiSeparation.ReturnGap
end

section
-- MixedReturnSign
namespace MinkowskiSeparation.ReturnGap
open Matrix Set
end MinkowskiSeparation.ReturnGap
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.ReturnGap Matrix MinkowskiSeparation.Jump
noncomputable def wordMatrix (w:Word):Mat:=!![(w.a:ℝ), w.c; w.b,w.d]
noncomputable def futureCol (z:ℝ):Vec:=![(1:ℝ),z]
theorem order_of_expansion {s:Box} {w:Word} {z u:ℝ} {F:ℝ→ℝ} (zp:0 ≤ z) (up:0 ≤ u)
    (bp:0 < s.b) (bm:0 < s.m) (cp:0 < (w.act s).b) (wp:0 < w.m)
    (one:SecantSupport F s z) (two:SecantSupport F (w.act s) u)
    (Z:(w.m:ℝ) < (weight (w.act s) z/weight s z)^2)
    (U:(w.m:ℝ) < (weight (w.act s) u/weight s u)^2):z ≤ u:=by
  have wz:0 < weight s z:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have tz:0 < weight (w.act s) z:=by unfold weight;positivity
  have tu:0 < weight (w.act s) u:=by unfold weight;positivity
  have sq:=Real.sq_sqrt (by positivity : 0 ≤ (w.m:ℝ))
  have az:Real.sqrt (w.m:ℝ)*weight s z < weight (w.act s) z:=(lt_div_iff₀ wz).mp
    ((sq_lt_sq₀ (Real.sqrt_nonneg _) (div_pos tz wz).le).mp (by rwa [sq]))
  have au:Real.sqrt (w.m:ℝ)*weight s u < weight (w.act s) u:=(lt_div_iff₀ wu).mp
    ((sq_lt_sq₀ (Real.sqrt_nonneg _) (div_pos tu wu).le).mp (by rwa [sq]))
  apply secant_order zp up one two
  apply (div_lt_div_iff₀ (mul_pos tz tu) (mul_pos wz wu)).mpr
  have prod':=mul_le_mul_of_nonneg_left au.le (mul_nonneg (Real.sqrt_nonneg (w.m:ℝ)) wz.le)
  have c: (w.m:ℝ)*(weight s z*weight s u) < weight (w.act s) z*weight (w.act s) u:=by
    nlinarith only [prod',mul_lt_mul_of_pos_right az tu,congrArg (fun t=>t*(weight s z*weight s u)) sq]
  change ((s.m*w.m:ℕ):ℝ)*_ < _
  rw [Nat.cast_mul,mul_assoc]
  exact mul_lt_mul_of_pos_left c (by exact_mod_cast bm)
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ContractingSecant
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.Jump
theorem order_of_contraction {s:Box} {w:Word} {z u:ℝ} {F:ℝ→ℝ} (zp:0 ≤ z) (up:0 ≤ u)
    (bp:0 < s.b) (bm:0 < s.m) (cp:0 < (w.act s).b) (wp:0 < w.m)
    (one:SecantSupport F s z) (two:SecantSupport F (w.act s) u)
    (Z:(weight (w.act s) z/weight s z)^2 < (w.m:ℝ))
    (U:(weight (w.act s) u/weight s u)^2 < (w.m:ℝ)):u ≤ z:=by
  have wz:0 < weight s z:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have tz:0 < weight (w.act s) z:=by unfold weight;positivity
  have tu:0 < weight (w.act s) u:=by unfold weight;positivity
  have sq:=Real.sq_sqrt (by positivity : 0 ≤ (w.m:ℝ))
  have az:weight (w.act s) z < Real.sqrt (w.m:ℝ)*weight s z:=(div_lt_iff₀ wz).mp
    ((sq_lt_sq₀ (div_pos tz wz).le (Real.sqrt_nonneg _)).mp (by rwa [sq]))
  have au:weight (w.act s) u < Real.sqrt (w.m:ℝ)*weight s u:=(div_lt_iff₀ wu).mp
    ((sq_lt_sq₀ (div_pos tu wu).le (Real.sqrt_nonneg _)).mp (by rwa [sq]))
  apply secant_order up zp two one
  apply (div_lt_div_iff₀ (mul_pos wu wz) (mul_pos tu tz)).mpr
  have part:=mul_lt_mul_of_pos_right au tz
  have whole:=mul_le_mul_of_nonneg_left az.le (mul_nonneg (Real.sqrt_nonneg (w.m:ℝ)) wu.le)
  have goal_:weight (w.act s) u*weight (w.act s) z < (w.m:ℝ)*(weight s u*weight s z):=by
    nlinarith only [part,whole,congrArg (fun t=>t*(weight s u*weight s z)) sq]
  change (s.m:ℝ)*_ < ((s.m*w.m:ℕ):ℝ)*_
  rw [Nat.cast_mul,mul_assoc]
  exact mul_lt_mul_of_pos_left goal_ (by exact_mod_cast bm)
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- RauzySuffixOrder
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem suffix_label_order {x:ℝ} (xp:0≤x) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ)) (det:k*(m:ℤ)+1=a*(L:ℤ))
    {H:ℕ→ℤ} (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (bit x)) b t)
    {u v:ℕ} (up:H u=k) (down:H v=k-1):suffixValue x u < suffixValue x v:=by
  have two:2≤L:=by omega
  let d:=L-2
  have len:(d:ℤ)=(L:ℤ)-2:=by dsimp[d];omega
  have c:=((short_collision kp kl det (h:=k-1) (g:=k) (by omega) (by omega) kp.le kl (by omega)).mpr ⟨rfl,rfl⟩)
  have counts(t:ℕ) (fit:t≤d):subcounts (zeroPrefix (bit x)) u t=subcounts (zeroPrefix (bit x)) v t:=by
    rw [←read_ u t (by omega),←read_ v t (by omega),up,down]
    exact (c t (by positivity) (by omega)).symm
  have common:block (bit x) u d=block (bit x) v d:=by
    apply block_of_agreement;intro j jl
    exact same_digit (counts j jl.le) (counts (j+1) (by omega))
  obtain ⟨left,right⟩:=late_symbol kp kl
  have symb (b:ℕ):increment (zeroPrefix (bit x)) (b+d)=(if bit x (b+d) then 0 else 1):=by
    unfold increment;rw [zeroPrefix];ring
  have U:=MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.same_coding two (read_ u)
  have V:=MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.same_coding two (read_ v)
  change increment _ (u+d)=_ at U
  change increment _ (v+d)=_ at V
  rw [up,left,symb] at U;rw [down,right,symb] at V
  have lastU:bit x (u+d)=false:=by cases eq:bit x (u+d) <;> simp_all
  have lastV:bit x (v+d)=true:=by cases eq:bit x (v+d) <;> simp_all
  have order:block (bit x) u (d+1)<block (bit x) v (d+1):=by rw [block.eq_2,block.eq_2,common,lastU,lastV];simp
  rw [←suffix_shift xp,←suffix_shift xp] at order
  by_contra! rev
  have wrong:address (suffixValue x v) (d+1)≤address (suffixValue x u) (d+1):=
    Nat.floor_mono (mul_le_mul_of_nonneg_left rev (by positivity))
  omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReturnLabelSecants
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Set
theorem shift_blocks (s:ℕ→Bool) (T b q:ℕ):block (fun j=>s (T+j)) b q=block s (T+b) q:=by
  induction q with
  | zero=>rfl
  | succ q ih=>rw [block.eq_2,block.eq_2,ih,Nat.add_assoc]
theorem shifted_return_cutoff {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃C:ℕ,∀ (T:ℕ) (H:ℕ→ℤ) (L:ℕ) (k:ℤ),
      (∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t) →
      ∀b q N:ℕ,0<q → q<L → (∀i≤N,H (b+i*q)=H b) → (N+1)*q<T+b+2*q+C:=by
  obtain ⟨C,limit⟩:=bounded_repeat_excess xp bad
  refine ⟨C,fun T H L k read_ b q N qp ql copies=>?_⟩
  have rep:=repeated_return_blocks read_ qp ql copies
  rw [shift_blocks,shift_blocks] at rep
  have bound:=limit (T+b) (T+(b+q)) (N*q) (by omega) rep
  rw [Nat.add_mul,Nat.one_mul];omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- RauzyLabelCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem constant_times {H:ℕ→ℤ} {A:ℕ→ℕ} {u:ℤ} {q j:ℕ}
    (step:∀i,H (A i)=u → A (i+1)=A i+q) (same:∀i<j,H (A i)=u):
    A j=A 0+j*q:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [step j (same j (by omega)),ih (fun i less=>same i (by omega)),Nat.add_mul,Nat.one_mul];omega
theorem label_cutoff {T C:ℕ} {H:ℕ→ℤ} {A:ℕ→ℕ} {u:ℤ} {q:ℕ} (qp:0<q)
    (budget:∀b N:ℕ,(∀i≤N,H (b+i*q)=H b) → (N+1)*q<T+b+2*q+C)
    (step:∀i,H (A i)=u → A (i+1)=A i+q)
    (forbid:∀i,H (A i)≠u → H (A (i+1))=u → H (A (i+2))≠u):
    ∃s:ℕ,T+A s<2*(T+A 0)+2*q+C ∧ H (A s)≠u ∧
      ∀i≥s,¬(H (A i)=u ∧ H (A (i+1))=u):=by
  classical
  have escape:∃i,H (A i)≠u:=by
    by_contra! all_
    let N:=T+A 0+2*q+C
    have hits:∀i≤N,H (A 0+i*q)=H (A 0):=by
      intro i _
      rw [←constant_times (j:=i) step (fun k _=>all_ k),all_,all_]
    have high:=budget (A 0) N hits
    have low:N+1≤(N+1)*q:=by simpa using Nat.mul_le_mul_left (N+1) (show 1≤q by omega)
    omega
  let s:=Nat.find escape
  have changed:H (A s)≠u:=Nat.find_spec escape
  have first:∀i<s,H (A i)=u:=fun i hi=>Classical.not_not.mp (Nat.find_min escape hi)
  have distance:=constant_times step first
  have bounded:T+A s<2*(T+A 0)+2*q+C:=by
    by_cases sz:s=0
    · rw [sz];omega
    · have init:=first 0 (by omega)
      have hits:∀i ≤ s-1,H (A 0+i*q)=H (A 0):=by
        intro i hi
        rw [←constant_times (j:=i) step (fun j hj=>first j (by omega)),first i (by omega),init]
      have high:=budget (A 0) (s-1) hits
      rw [show s-1+1=s by omega] at high
      omega
  refine ⟨s,bounded,changed,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base=>exact fun h=>changed h.1
  | succ i hi ih=>
    rintro ⟨x,y⟩
    by_cases p:H (A i)=u
    · exact ih ⟨p,x⟩
    · exact forbid i p x y
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- SupportedRationalCycles
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set
theorem suffix_compose {y : ℝ} (yp : 0 ≤ y) (m t : ℕ) :
    suffixValue (suffixValue y m) t=suffixValue y (m+t) := by
  unfold suffixValue
  change (2:ℝ)^t*((2:ℝ)^m*y-address y m)-address (suffixValue y m) t=_
  rw [suffix_shift yp,block_address yp,pow_add]
  push_cast
  ring
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- AffineExtremalCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology
theorem suffix_bit {y : ℝ} (yp : 0 ≤ y) (m n : ℕ) : bit (suffixValue y m) n=bit y (m+n) := by
  change decide (address (suffixValue y m) (n+1)≠2*address (suffixValue y m) n)=_
  rw [suffix_shift yp,suffix_shift yp,block.eq_2]
  cases b:bit y (m+n) <;> simp
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- RauzyScheduledReturns
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
def visits (H:ℕ→ℤ) (k:ℤ) (m n b:ℕ):ℕ→ℕ
  | 0=>b
  | i+1=>let v:=visits H k m n b i; v+if H v=k then m else n
theorem visit_schedule {k L a:ℤ} {m n:ℕ} (kp:0<k) (kl:k<L) (mp:0 < m) (np:0 < n)
    (len:L=(m:ℤ)+n) (det:k*(m:ℤ)+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ) (start:central k (H b)):
    let A:=visits H k m n b
    (∀i,central k (H (A i))) ∧ StrictMono A ∧
      ∀i j,A i<j → j<A (i+1) → ¬central k (H j):=by
  let A:=visits H k m n b
  have step (i:ℕ):A (i+1)=A i+(if H (A i)=k then m else n):=rfl
  have next (i:ℕ) (hit:central k (H (A i))):
      central k (H (A (i+1))) ∧ ∀j,A i<j → j<A (i+1) → ¬central k (H j):=by
    obtain ⟨r,tag,new_,between⟩:=exact_return_walk kp kl mp np len det walk _ hit
    have dist:A (i+1)=A i+r:=by
      rcases tag with ⟨eq,rfl⟩|⟨eq,rfl⟩
      · simp [step,eq]
      · rw [step,if_neg (show H (A i)≠k by omega)]
    rw [dist]
    refine ⟨new_,fun j lo hi=>?_⟩
    have apply_:=between (j-A i) (by omega) (by omega)
    rwa [Nat.add_sub_of_le lo.le] at apply_
  have all_ (i:ℕ):central k (H (A i)):=by
    induction i with
    | zero=>exact start
    | succ i ih=>exact (next i ih).1
  refine ⟨all_,strictMono_nat_of_lt_succ ?_,fun i=>(next i (all_ i)).2⟩
  intro i
  change A i<A (i+1)
  rw [step];split <;>omega
theorem shifted_label_order {x:ℝ} (xp:0≤x) (T:ℕ) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ))
    (det:k*(m:ℤ)+1=a*(L:ℤ)) {H:ℕ→ℤ}
    (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t)
    {i j:ℕ} (u:H i=k) (d:H j=k-1):suffixValue x (T+i)<suffixValue x (T+j):=by
  have same:(fun j=>bit x (T+j))=bit (suffixValue x T):=funext (fun j=>(suffix_bit xp T j).symm)
  rw [same] at read_
  have pos:0 ≤ suffixValue x T:=sub_nonneg.mpr (cell_address xp T).1
  simpa only [suffix_compose xp] using suffix_label_order pos kp kl det read_ u d
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ChristoffelTraceRules
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open MinkowskiSeparation.Jump
theorem assoc_word (u v w:Word) : (u.merge v).merge w=u.merge (v.merge w) := by
  cases u;cases v;cases w;unfold Word.merge;congr 1 <;> ring
theorem unit_left (u:Word) : Jump.unit.merge u=u := by
  cases u;simp [Jump.unit,Word.merge]
theorem unit_right (u:Word) : u.merge Jump.unit=u := by
  cases u;simp [Jump.unit,Word.merge]
def matrixWord : List Bool → Word
  | []=>Jump.unit
  | head::tail=>(if head then rbit else lbit).merge (matrixWord tail)
theorem append_matrix (x y:List Bool) : matrixWord (x++y)=(matrixWord x).merge (matrixWord y) := by
  induction x with
  | nil=>simp [matrixWord,unit_left]
  | cons a x ih=>simp only [List.cons_append,matrixWord,ih,assoc_word]
def trace (w:Word) : ℤ:=(w.a:ℤ)+w.d
def determinant (w:Word) : ℤ:=(w.a:ℤ)*w.d-(w.b:ℤ)*w.c
theorem determinant_merge (u v:Word) : determinant (u.merge v)=determinant u*determinant v := by
  unfold determinant Word.merge;push_cast;ring
theorem determinant_one (w:List Bool) : determinant (matrixWord w)=1 := by
  induction w with
  | nil=>decide
  | cons b w ih=>
    rw [matrixWord,determinant_merge,ih,mul_one]
    cases b <;> decide
theorem trace_conjugate (u v:Word) : trace (u.merge v)=trace (v.merge u) := by
  unfold trace Word.merge;push_cast;ring
theorem double_trace (u v:Word) :
    trace (u.merge (u.merge v))=trace u*trace (u.merge v)-determinant u*trace v := by
  unfold trace determinant Word.merge;push_cast;ring
theorem mediant_traces {a b:ℤ} {m n:ℕ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n) :
    let A:=matrixWord (word a m)
    let B:=matrixWord (word b n)
    let C:=matrixWord (word (a+b) (m+n))
    C=B.merge A ∧ trace (B.merge C)=trace B*trace C-trace A ∧
      trace (C.merge A)=trace A*trace C-trace B := by
  dsimp only
  let A:=matrixWord (word a m)
  let B:=matrixWord (word b n)
  rw [word_mediant det mp np,append_matrix]
  change B.merge A=B.merge A ∧ _ ∧ _
  have dA:determinant A=1:=determinant_one _
  have dB:determinant B=1:=determinant_one _
  refine ⟨rfl,?_,?_⟩
  · change trace (B.merge (B.merge A))=_
    rw [double_trace,dB,one_mul]
  · change trace ((B.merge A).merge A)=trace A*trace (B.merge A)-trace B
    rw [trace_conjugate (B.merge A) A,←assoc_word,trace_conjugate (A.merge B) A,
      double_trace,dA,one_mul,trace_conjugate A B]
theorem reversed_matrix (w:List Bool) :
    let M:=matrixWord w
    let R:=matrixWord w.reverse
    R.a=M.d ∧ R.b=M.b ∧ R.c=M.c ∧ R.d=M.a := by
  induction w with
  | nil=>decide
  | cons b w ih=>
    dsimp only at ih ⊢
    obtain ⟨a,b',c,d⟩:=ih
    rw [List.reverse_cons,append_matrix]
    cases b <;> simp [matrixWord,Jump.unit,Word.merge,lbit,rbit,a,b',c,d,Nat.add_comm]
theorem initial_traces :
    trace (matrixWord (word 1 5))=6 ∧ trace (matrixWord (word 1 6))=7 ∧
      trace (matrixWord (word 2 11))=40 := by decide +kernel
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
end

section
-- PalindromicSwaps
namespace MinkowskiSeparation.Swaps
def energy (x y : ℝ) := x^2+3*x*y+y^2
def mass (b d x y : ℝ) := b*x+d*y
end MinkowskiSeparation.Swaps
end

section
-- SwapProjectiveDistortion
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump
open scoped NNReal
noncomputable section
abbrev V:=ℝ≥0 × ℝ≥0
def scaled (s:ℝ≥0) (u:V):V:=(s*u.1,s*u.2)
def applyWord (A:Word) (u:V):V:=(A.a*u.1+A.c*u.2,A.b*u.1+A.d*u.2)
def Q (u:V):ℝ≥0:=u.1^2+3*u.1*u.2+u.2^2
def pair (l u:V):ℝ≥0:=l.1*u.1+l.2*u.2
def score (A B:Word) (u l:V):ℝ≥0:=Q (applyWord A u)*pair l (applyWord B u)
theorem apply_mono (A:Word) {u v:V} (h:u ≤ v):applyWord A u ≤ applyWord A v:=by
  obtain ⟨x,y⟩:=h
  constructor  <;> dsimp [applyWord]  <;> gcongr
theorem score_mono (A B:Word) {u v l m:V} (hu:u ≤ v) (hl:l ≤ m):score A B u l ≤ score A B v m:=by
  obtain ⟨a,b⟩:=apply_mono A hu
  obtain ⟨c,d⟩:=apply_mono B hu
  obtain ⟨e,f⟩:=hl
  unfold score Q pair
  gcongr
theorem score_scaled (A B:Word) (s t:ℝ≥0) (u l:V):
    score A B (scaled s u) (scaled t l)=s^3*t*score A B u l:=by
  dsimp [score,Q,pair,applyWord,scaled];ring
/-- The same common scaling applies to the numerator and denominator. -/
def cone (h:ℝ≥0) (e u:V):Prop:=∃ s:ℝ≥0,0 < s ∧ scaled s e ≤ u ∧ u ≤ scaled (h*s) e
theorem compare {h g:ℝ≥0} {e u k l:V} (hu:cone h e u) (hl:cone g k l) (A B C D:Word):
    score A B u l*score C D e k  ≤  h^3*g*(score A B e k*score C D u l):=by
  obtain ⟨s,sp,ul,um⟩:=hu
  obtain ⟨t,tp,ll,lm⟩:=hl
  have upper:=score_mono A B um lm
  have lower:=score_mono C D ul ll
  rw [score_scaled] at upper lower
  have cp:0 < s^3*t:=by positivity
  apply (mul_le_mul_iff_right₀ cp).mp
  calc
    s^3*t*(score A B u l*score C D e k)=score A B u l*(s^3*t*score C D e k):=by ring
    _ ≤ ((h*s)^3*(g*t)*score A B e k)*score C D u l:=mul_le_mul' upper lower
    _=s^3*t*(h^3*g*(score A B e k*score C D u l)):=by ring
theorem slope_cone {z v h:ℝ≥0} (vp:0 < v) (zp:0 < z) (one:1 ≤ h) (a:z ≤ h*v) (b:v ≤ h*z):
    cone h (1,v) (1,z):=by
  by_cases below:v ≤ z
  · refine ⟨1,zero_lt_one,?_,?_⟩
    · exact ⟨by simp [scaled],by simpa [scaled] using below⟩
    · exact ⟨by simpa [scaled] using one,by simpa [scaled] using a⟩
  · have zv:z ≤ v:=le_of_not_ge below
    have s:z/v ≤ 1:=(div_le_one vp).mpr zv
    have hr:1 ≤ h*(z/v):=by rw [←mul_div_assoc];exact (one_le_div vp).mpr b
    refine ⟨z/v,div_pos zp vp,?_,?_⟩
    · exact ⟨by simpa [scaled] using s,by simp [scaled,div_mul_cancel₀ _ vp.ne']⟩
    · refine ⟨by simpa [scaled] using hr,?_⟩
      change z ≤ h*(z/v)*v
      rw [mul_assoc,div_mul_cancel₀ _ vp.ne']
      simpa using mul_le_mul_of_nonneg_right one (zero_le : 0 ≤ z)
theorem flip_cone {h:ℝ≥0} {e u:V} (co:cone h e u):cone h e.swap u.swap:=by
  obtain ⟨s,hs,lo,hi⟩:=co
  exact ⟨s,hs,⟨lo.2,lo.1⟩,⟨hi.2,hi.1⟩⟩
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- MatchedSwapCones
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
def ray (a b c d z:ℝ≥0):ℝ≥0:=(b+d*z)/(a+c*z)
theorem range_ray {a b c d:ℝ≥0} (ap:0<a) (cp:0<c) (det:a*d=b*c+1) (z:ℝ≥0):
    b/a ≤ ray a b c d z ∧ ray a b c d z ≤ d/c:=by
  have den:0<a+c*z:=by positivity
  have order:b*c ≤ a*d:=by rw [det];simp
  unfold ray
  constructor
  · apply (div_le_div_iff₀ ap den).mpr
    calc b*(a+c*z)=a*b+(b*c)*z:=by ring
         _ ≤ a*b+(a*d)*z:=add_le_add_right (mul_le_mul_of_nonneg_right order zero_le) _
         _=(b+d*z)*a:=by ring
  · apply (div_le_div_iff₀ den cp).mpr
    calc (b+d*z)*c=b*c+d*(c*z):=by ring
         _ ≤ a*d+d*(c*z):=add_le_add_left order _
         _=d*(a+c*z):=by ring
theorem diameter_ray {a b c d:ℝ≥0} (ap:0<a) (bp:0<b) (cp:0<c) (det:a*d=b*c+1) (z v:ℝ≥0):
    cone (1+1/(b*c)) (1,ray a b c d v) (1,ray a b c d z):=by
  have rel:d/c=(1+1/(b*c))*(b/a):=by
    field_simp [ap.ne',bp.ne',cp.ne']
    simpa [mul_comm] using det
  have bound (x y:ℝ≥0):ray a b c d x ≤ (1+1/(b*c))*ray a b c d y:=by
    have H:=(range_ray ap cp det x).2
    rw [rel] at H
    exact H.trans (mul_le_mul_of_nonneg_left (range_ray ap cp det y).1 zero_le)
  have pos (x:ℝ≥0):0<ray a b c d x:=(div_pos bp ap).trans_le (range_ray ap cp det x).1
  exact slope_cone (pos v) (pos z) (by simp) (bound z v) (bound v z)
def Floor (n:ℕ) (w:Word):Prop:=n ≤ w.a ∧ n ≤ w.b ∧ n ≤ w.c ∧ n ≤ w.d
theorem floor_merge {h j:ℕ} {u v:Word} (x:Floor h u) (y:Floor j v):
    Floor (2*h*j) (u.merge v):=by
  obtain ⟨a,b,c,d⟩:=x
  obtain ⟨e,f,g,i⟩:=y
  have two:2*h*j=h*j+h*j:=by ring
  rw [two];unfold Floor Word.merge
  exact ⟨Nat.add_le_add (Nat.mul_le_mul a e) (Nat.mul_le_mul c f),
    Nat.add_le_add (Nat.mul_le_mul b e) (Nat.mul_le_mul d f),
    Nat.add_le_add (Nat.mul_le_mul a g) (Nat.mul_le_mul c i),
    Nat.add_le_add (Nat.mul_le_mul b g) (Nat.mul_le_mul d i)⟩
theorem mixed_six : ∀ a b c d e f:Bool,
    true∈[a,b,c,d,e,f] → false∈[a,b,c,d,e,f] → Floor 1 (matrixWord [a,b,c,d,e,f]):=by
  unfold Floor
  decide +kernel
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- PalindromicSwapMargin
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump
open scoped NNReal
noncomputable section
def A:=lbit.merge rbit
def B:=rbit.merge lbit
def sandwich (s v:Word):Word:=(s.merge v).merge s
def top (v s t:Word) (u l:V):ℝ≥0:=score (v.merge t) (sandwich s v) u l
def bottom (v t:Word) (u l:V):ℝ≥0:=score Jump.unit (sandwich t v) u l
theorem mirror (v:Word) (diag:v.a=v.d) (e:V):
    pair e.swap (applyWord (sandwich A v) e)=pair e.swap (applyWord (sandwich B v) e):=by
  dsimp [pair,applyWord,sandwich,Word.merge,A,B,lbit,rbit]
  push_cast
  rw [diag];ring
theorem ideal {v s t:Word} (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    {e:V} {lam:ℝ≥0} (eigen:applyWord (v.merge t) e=scaled lam e):
    top v s t e e.swap=lam^2*bottom v t e e.swap:=by
  have mir:pair e.swap (applyWord (sandwich s v) e)=pair e.swap (applyWord (sandwich t v) e):=by
    rcases op with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mirror v pal e
    · exact (mirror v pal e).symm
  unfold top bottom score
  rw [mir,eigen]
  dsimp [Q,scaled,applyWord,Jump.unit]
  push_cast
  ring
theorem palindromic_bounds {v s t:Word} (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    {e u l:V} {lam h g:ℝ≥0} (eigen:applyWord (v.merge t) e=scaled lam e)
    (pos:0 < bottom v t e e.swap) (hu:cone h e u) (hl:cone g e.swap l):
    top v s t u l ≤ (h^3*g*lam^2)*bottom v t u l ∧
    lam^2*bottom v t u l ≤ (h^3*g)*top v s t u l:=by
  have one:=compare hu hl (v.merge t) (sandwich s v) Jump.unit (sandwich t v)
  have two:=compare hu hl Jump.unit (sandwich t v) (v.merge t) (sandwich s v)
  change top v s t u l*bottom v t e e.swap ≤ h^3*g*(top v s t e e.swap*bottom v t u l) at one
  change bottom v t u l*top v s t e e.swap ≤ h^3*g*(bottom v t e e.swap*top v s t u l) at two
  rw [ideal pal op eigen] at one two
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    calc top v s t u l*bottom v t e e.swap ≤ _:=one
         _=(h^3*g*lam^2*bottom v t u l)*bottom v t e e.swap:=by ring
  · apply (mul_le_mul_iff_left₀ pos).mp
    calc lam^2*bottom v t u l*bottom v t e e.swap=bottom v t u l*(lam^2*bottom v t e e.swap):=by ring
         _ ≤ _:=two
         _=h^3*g*top v s t u l*bottom v t e e.swap:=by ring
theorem strict_tests {n d h v b:ℝ≥0} (dp:0<d) (max_:n ≤ h*v*d) (min_:v*d ≤ h*n):
    (h*v < b → n < b*d) ∧ (h*b < v → b*d < n):=by
  constructor
  · intro lt;exact max_.trans_lt (mul_lt_mul_of_pos_right lt dp)
  · intro lt;by_contra! bad
    have z:=mul_le_mul_of_nonneg_left bad (zero_le : 0 ≤ h)
    have fail:h*(b*d) < v*d:=by rw [←mul_assoc];exact mul_lt_mul_of_pos_right lt dp
    exact (not_lt_of_ge (min_.trans z)) fail
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- TwoSwapComparison
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump
open scoped NNReal
noncomputable section
theorem apply_merge (a b:Word) (u:V):applyWord (a.merge b) u=applyWord a (applyWord b u):=by
  ext <;> dsimp [applyWord,Word.merge] <;> push_cast <;> ring
def rowWord (l:V) (a:Word):V:=(l.1*a.a+l.2*a.b,l.1*a.c+l.2*a.d)
theorem move_row (l u:V) (a:Word):pair (rowWord l a) u=pair l (applyWord a u):=by
  dsimp [pair,rowWord,applyWord];ring
def productPair (l u:V) (s t:Word):ℝ≥0:=pair l (applyWord s u)*pair l (applyWord t u)
theorem cancel_swap {c d n r b q f:ℝ≥0} (rp:0<r):
    (c*d ≤ r*f → r*b*q ≤ c*n → b*q*d ≤ f*n) ∧
    (r*f ≤ c*d → c*n ≤ r*b*q → f*n ≤ b*q*d):=by
  constructor
  · intro first second
    apply (mul_le_mul_iff_right₀ rp).mp
    calc r*(b*q*d)=(r*b*q)*d:=by ring
         _ ≤ (c*n)*d:=mul_le_mul_of_nonneg_right second zero_le
         _=(c*d)*n:=by ring
         _ ≤ (r*f)*n:=mul_le_mul_of_nonneg_right first zero_le
         _=r*(f*n):=by ring
  · intro first second
    apply (mul_le_mul_iff_right₀ rp).mp
    calc r*(f*n)=(r*f)*n:=by ring
         _ ≤ (c*d)*n:=mul_le_mul_of_nonneg_right first zero_le
         _=(c*n)*d:=by ring
         _ ≤ (r*b*q)*d:=mul_le_mul_of_nonneg_right second zero_le
         _=r*(b*q*d):=by ring
/-- Opposite adjacent swaps necessarily order the two homogeneous scores. -/
theorem two_swaps (v s t:Word) (u l:V) {r b:ℝ≥0} (rp:0<r):
    let f:=applyWord (v.merge t) u
    let k:=rowWord l (s.merge v)
    (productPair l f s t ≤ r*Q f → r*b*Q u ≤ productPair k u s t →
        b*bottom v t u l ≤ top v s t u l) ∧
    (r*Q f ≤ productPair l f s t → productPair k u s t ≤ r*b*Q u →
        top v s t u l ≤ b*bottom v t u l):=by
  dsimp only
  let f:=applyWord (v.merge t) u
  let c:=pair l (applyWord s f)
  let d:=pair l (applyWord (sandwich t v) u)
  let n:=pair l (applyWord (sandwich s v) u)
  have ds:pair l (applyWord t f)=d:=by dsimp [f,d,sandwich];simp only [apply_merge]
  have left:productPair l f s t=c*d:=by rw [productPair,ds]
  have right:productPair (rowWord l (s.merge v)) u s t=c*n:=by
    dsimp [productPair,c,f,n,sandwich]
    simp only [move_row,apply_merge];ring
  have id:applyWord Jump.unit u=u:=by ext <;> simp [applyWord,Jump.unit]
  change (_ ≤ r*Q f → _ ≤ _ → _) ∧ (_ ≤ _ → _ ≤ _ → _)
  rw [left,right]
  dsimp only [bottom,top,score]
  rw [id]
  have test:=cancel_swap (c:=c) (d:=d) (n:=n) (b:=b) (q:=Q u) (f:=Q f) rp
  simpa only [mul_assoc] using test
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- PositiveSwapEigenray
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
theorem positive_ray (a b c d:ℝ) (bp:0<b) (cp:0<c):
    ∃ z:ℝ,0<z ∧ (a+c*z)*z=b+d*z:=by
  let s:=Real.sqrt ((a-d)^2+4*b*c)
  have sq:s^2=(a-d)^2+4*b*c:=Real.sq_sqrt (by positivity)
  have lim:|a-d| < s:=by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,sq];linarith only [mul_pos bp cp]
  let z:=(s-(a-d))/(2*c)
  have pos:0<z:=div_pos (sub_pos.mpr ((le_abs_self _).trans_lt lim)) (by positivity)
  refine ⟨z,pos,?_⟩
  dsimp [z]
  field_simp [cp.ne']
  nlinarith only [sq]
theorem positive_eigen (w:Word) (fl:Floor 1 w) (det:determinant w=1):
    ∃ z lam:ℝ≥0,0<z ∧ 1<lam ∧ applyWord w (1,z)=scaled lam (1,z) ∧
      lam^2+1=((w.a:ℝ≥0)+w.d)*lam:=by
  obtain ⟨ap,bp,cp,dp⟩:=fl
  have bp':0<(w.b:ℝ):=by exact_mod_cast bp
  have cp':0<(w.c:ℝ):=by exact_mod_cast cp
  obtain ⟨z,zp,h⟩:=positive_ray w.a w.b w.c w.d bp' cp'
  let v:ℝ≥0:=⟨z,zp.le⟩
  let lam:ℝ≥0:=w.a+w.c*v
  have vp:0<v:=zp
  have lp:1<lam:=by
    have ha:1 ≤ (w.a:ℝ≥0):=by exact_mod_cast ap
    exact ha.trans_lt (lt_add_of_pos_right _ (mul_pos (by exact_mod_cast cp : 0<(w.c:ℝ≥0)) vp))
  refine ⟨v,lam,vp,lp,?_,?_⟩
  · ext
    · simp [lam,applyWord,scaled]
    · change (w.b:ℝ)*1+w.d*z=((w.a:ℝ)+w.c*z)*z
      simpa using h.symm
  · apply NNReal.eq
    change ((w.a:ℝ)+w.c*z)^2+1=(w.a+w.d)*((w.a:ℝ)+w.c*z)
    have hd:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
    have hd':(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast hd
    linear_combination (w.c:ℝ)*h-hd'
theorem trace_margin {t l w:ℝ} (eig:l^2+1=t*l) (lp:1<l) (wp:1≤w):
    (w*t^2 < (w+1)^2 ↔ l^2 < w) ∧ ((w+1)^2 < w*t^2 ↔ w < l^2):=by
  have id:l^2*(w*t^2-(w+1)^2)=(l^2-w)*(l^2*w-1):=by
    linear_combination -w*(t*l+l^2+1)*eig
  have lpos:0<l^2:=sq_pos_of_pos (by linarith)
  have lg:1<l^2:=by nlinarith only [lp,mul_pos (sub_pos.mpr lp) (show 0<l+1 by linarith)]
  have fac:0<l^2*w-1:=by
    have q:=mul_le_mul_of_nonneg_left wp lpos.le
    linarith only [q,lg]
  constructor
  · constructor
    · intro h
      have neg:=mul_neg_of_pos_of_neg lpos (sub_neg.mpr h)
      rw [id] at neg
      by_contra! bad
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr bad) fac.le)) neg
    · intro h
      have neg:=mul_neg_of_neg_of_pos (sub_neg.mpr h) fac
      rw [←id] at neg
      by_contra! bad
      exact (not_lt_of_ge (mul_nonneg lpos.le (sub_nonneg.mpr bad))) neg
  · constructor
    · intro h
      have pos:=mul_pos lpos (sub_pos.mpr h)
      rw [id] at pos
      exact sub_pos.mp ((mul_pos_iff_of_pos_right fac).mp pos)
    · intro h
      have pos:=mul_pos (sub_pos.mpr h) fac
      rw [←id] at pos
      exact sub_pos.mp ((mul_pos_iff_of_pos_left lpos).mp pos)
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- SwapContextBlocks
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
theorem enlarge {h g:ℝ≥0} {e u:V} (le_:h ≤ g) (co:cone h e u):cone g e u:=by
  obtain ⟨s,hs,lo,hi⟩:=co
  refine ⟨s,hs,lo,hi.trans ?_⟩
  constructor <;> dsimp [scaled] <;> gcongr
def wordRay (w:Word) (z:ℝ≥0):ℝ≥0:=ray w.a w.b w.c w.d z
def distortion (k:ℕ):ℝ≥0:=1+1/4^k
theorem word_cone {w:Word} {k:ℕ} (low:Floor (2^k) w) (det:determinant w=1) (z v:ℝ≥0):
    cone (distortion k) (1,wordRay w v) (1,wordRay w z):=by
  obtain ⟨a,b,c,d⟩:=low
  have t:0<2^k:=Nat.two_pow_pos _
  have A:0<(w.a:ℝ≥0):=by exact_mod_cast t.trans_le a
  have B:0<(w.b:ℝ≥0):=by exact_mod_cast t.trans_le b
  have C:0<(w.c:ℝ≥0):=by exact_mod_cast t.trans_le c
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:(w.a:ℕ)*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  apply enlarge _ (diameter_ray A B C (by exact_mod_cast eq) z v)
  unfold distortion
  gcongr 1
  apply one_div_le_one_div_of_le (by positivity)
  have bc:=Nat.mul_le_mul b c
  rw [←Nat.mul_pow,show 2*2=4 by decide] at bc
  exact_mod_cast bc
theorem reversed_row (w:List Bool) (u:V):
    rowWord u.swap (matrixWord w.reverse)=(applyWord (matrixWord w) u).swap:=by
  obtain ⟨a,b,c,d⟩:=reversed_matrix w
  apply Prod.ext <;> dsimp [rowWord,applyWord] <;> simp only [a,b,c,d] <;> ring
theorem pal_diagonal {v:List Bool} (pal:v.reverse=v):(matrixWord v).a=(matrixWord v).d:=by
  simpa only [pal] using (reversed_matrix v).1
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- MixedTraceBuffer
namespace MinkowskiSeparation.ReturnGap
theorem square_skips_eight {t L:ℕ} (big:4≤L) (above:2^L+8≤t^2):2^L+9≤t^2:=by
  have pow:16∣(2:ℕ)^L:=pow_dvd_pow 2 big
  have squares:∀i:Fin 16,i.val^2%16≠8:=by decide
  have ne:t^2%16≠8:=by
    intro eq
    have mod:(t%16)^2%16=8:=by rwa [←Nat.pow_mod]
    exact squares ⟨t%16,Nat.mod_lt _ (by decide)⟩ mod
  have small:2^L%16=0:=Nat.mod_eq_zero_of_dvd pow
  omega
theorem buffered_direction {A B g:ℝ} {t L:ℕ} (a:3 ≤ A) (b:3 ≤ B) (large:max A B ≤ (t:ℝ))
    (big:6 ≤ L) (parity:t%2=1-L%2)
    (fricke:(A+1/A)^2+(B+1/B)^2+(t:ℝ)^2-(A+1/A)*(B+1/B)*t=5)
    (interval:g∈Set.Icc (A*B) (A*B+max (A/(A-1/A)) (B/(B-1/B))*((t:ℝ)-A*B-1/(A*B)))):
    (t^2<2^L ∧ g^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<g^2):=by
  let h:ℝ:=t-A*B-1/(A*B)
  obtain ⟨hp,eq⟩:=fricke_twist a b large fricke
  obtain ⟨_,hi,lo⟩:=four_rates a b hp eq
  have rearr:A*B+1/(A*B)+h=t:=by dsimp[h];ring
  change A*B+max _ _*h < A*B+1/(A*B)+h at hi
  change (A*B+1/(A*B)+h)^2<(A*B)^2+8 at lo
  rw [rearr] at hi lo
  have kp:0<A*B:=mul_pos (by linarith) (by linarith)
  have gp:=kp.trans_le interval.1
  rcases trace_gap t L big parity with below|above
  · have hq:(t:ℝ)^2+1≤(2:ℝ)^L:=by exact_mod_cast (show t^2+1≤2^L by omega)
    have sq:g^2<(t:ℝ)^2:=sq_lt_sq' (by have:=Nat.cast_nonneg (α:=ℝ) t;linarith) (interval.2.trans_lt hi)
    exact Or.inl ⟨below,by linarith⟩
  · have extra:=square_skips_eight (by omega) above
    have hq:(2:ℝ)^L+9≤(t:ℝ)^2:=by exact_mod_cast extra
    exact Or.inr ⟨extra,by linarith only [hq,lo,pow_le_pow_left₀ kp.le interval.1 2]⟩
theorem distortion_allowance (L j:ℕ) (size:L+2≤j):
    (2:ℝ)^L*(1+1/(4:ℝ)^j)^2<(2:ℝ)^L+1:=by
  let E:ℝ:=2^L
  let D:ℝ:=4^j
  have e:0<E:=by dsimp[E];positivity
  have d:0<D:=by dsimp[D];positivity
  have d1:1≤D:=one_le_pow₀ (by norm_num) 
  have bound:16*E≤D:=by
    calc
      16*E ≤ 16*(4:ℝ)^L:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
      _ = (4:ℝ)^(L+2):=by rw [pow_add];ring
      _ ≤ D:=pow_le_pow_right₀ (by norm_num) size
  have h:0≤1/D:=by positivity
  have h1:1/D≤1:=(div_le_one d).mpr d1
  have tiny:3*E*(1/D)<1:=by
    rw [←mul_div_assoc, mul_one]
    apply (div_lt_one d).mpr
    linarith
  change E*(1+1/D)^2<E+1
  have sq:(1/D)^2≤1/D:=by nlinarith only [mul_nonneg h (sub_nonneg.mpr h1)]
  nlinarith only [mul_le_mul_of_nonneg_left sq e.le,tiny]
theorem distorted_gain_sign {g actual:ℝ} (gp:0≤g) (ap:0≤actual) (L j:ℕ) (size:L+2≤j)
    (upper:actual≤(1+1/(4:ℝ)^j)*g) (lower:g≤(1+1/(4:ℝ)^j)*actual):
    (g^2+1<(2:ℝ)^L → actual^2<(2:ℝ)^L) ∧ ((2:ℝ)^L+1<g^2 → (2:ℝ)^L<actual^2):=by
  let H:ℝ:=1+1/(4:ℝ)^j
  let E:ℝ:=2^L
  have bound:E*H^2<E+1:=distortion_allowance L j size
  have h1:1≤H:=by
    dsimp [H]
    have nn:0≤1/(4:ℝ)^j:=by positivity
    linarith only [nn]
  have h2:1≤H^2:=by nlinarith only [sq_nonneg (H-1),h1]
  have low:=pow_le_pow_left₀ gp lower 2
  have high:=pow_le_pow_left₀ ap upper 2
  change g^2≤(H*actual)^2 at low
  change actual^2≤(H*g)^2 at high
  rw [mul_pow] at low high
  change (g^2+1<E → actual^2<E) ∧ (E+1<g^2 → E<actual^2)
  constructor
  · intro lim
    have small:=mul_lt_mul_of_pos_left lim (show 0<H^2 by linarith)
    nlinarith only [small,bound,h2,high]
  · intro lim
    by_contra! opp
    nlinarith only [low,mul_le_mul_of_nonneg_left opp (sq_nonneg H),bound,lim]
end MinkowskiSeparation.ReturnGap
end

section
-- MatchedPastReturnGain
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
def returnGain (l u:V) (M:Word):ℝ≥0:=pair l (applyWord M u)/pair l u
theorem cone_return_gain {h:ℝ≥0} {l e u:V} (co:cone h e l) (M:Word) (ep:0<pair e u) (lp:0<pair l u):
    returnGain l u M≤h*returnGain e u M ∧ returnGain e u M≤h*returnGain l u M:=by
  obtain ⟨s,sp,low,high⟩:=co
  have bounds (v:V):s*pair e v≤pair l v ∧ pair l v≤(h*s)*pair e v:=by
    obtain ⟨ll,lr⟩:=low
    obtain ⟨hl,hr⟩:=high
    change s*e.1≤l.1 at ll
    change s*e.2≤l.2 at lr
    change l.1≤h*s*e.1 at hl
    change l.2≤h*s*e.2 at hr
    simp only [pair,mul_add,←mul_assoc]
    constructor <;> gcongr
  let v:=applyWord M u
  unfold returnGain
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ lp ep,div_le_div_iff₀ ep lp]
  constructor
  · apply (mul_le_mul_iff_right₀ sp).mp
    calc s*(pair l v*pair e u)=pair l v*(s*pair e u):=by ring
         _ ≤ ((h*s)*pair e v)*pair l u:=mul_le_mul' (bounds v).2 (bounds u).1
         _ = s*(h*pair e v*pair l u):=by ring
  · apply (mul_le_mul_iff_right₀ sp).mp
    calc s*(pair e v*pair l u)=(s*pair e v)*pair l u:=by ring
         _ ≤ pair l v*((h*s)*pair e u):=mul_le_mul' (bounds v).1 (bounds u).2
         _ = s*(h*pair l v*pair e u):=by ring
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- ActualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiSeparation.Swaps MinkowskiSeparation.Jump
noncomputable def u01 (z:ℝ):ℝ:=(1+z)/(2+z)
noncomputable def u10 (z:ℝ):ℝ:=(1+2*z)/(1+z)
noncomputable def leftMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (2+z) (1+z)
noncomputable def rightMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (1+z) (1+2*z)
noncomputable def pairMass (s:Box) (z:ℝ):ℝ:=leftMass s z*rightMass s z
theorem ordinate_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (zp:0≤ z) :
    ordinate f (u10 z)-ordinate f (u01 z)=1/4 := by
  have small:=Chart.reach_conjugacy (right_reach (left_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have large:=Chart.reach_conjugacy (left_reach (right_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have L:(u01 z)/(1+u01 z)=Chart.frac root.left.right 1 z:=by
    dsimp [u01,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  have R:(u10 z)/(1+u10 z)=Chart.frac root.right.left 1 z:=by
    dsimp [u10,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  unfold ordinate;rw [L,R]
  norm_num [root,Box.left,Box.right] at small large ⊢
  linarith only [small,large]
theorem scale_gap (s:Box) {z:ℝ} (zp:0≤ z) (bp:0 < s.b) :
    ((s.m:ℝ)/(weight s (u10 z)*weight s (u01 z)))*(u10 z-u01 z)=s.m*energy 1 z/pairMass s z := by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0≤(s.d:ℝ):=by positivity
  have x:0 < 1+z:=by linarith
  have y:0 < 2+z:=by linarith
  have w:0 < 1+2*z:=by linarith
  have l:0 < weight s (u01 z):=by unfold weight u01;positivity
  have r:0 < weight s (u10 z):=by unfold weight u10;positivity
  have leq:weight s (u01 z)*(2+z)=leftMass s z:=by
    unfold weight u01 leftMass mass;field_simp
  have req:weight s (u10 z)*(1+z)=rightMass s z:=by
    unfold weight u10 rightMass mass;field_simp
  have num:(u10 z-u01 z)*((2+z)*(1+z))=energy 1 z:=by
    unfold u10 u01 energy;field_simp;ring
  unfold pairMass
  rw [←leq,←req,←num]
  field_simp
theorem peak_swap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (bp:0 < s.b) {z:ℝ} (zp:0≤ z) :
    (SecantSupport (ordinate f) s (u01 z) → pairMass s z ≤ 4*s.m*energy 1 z) ∧
    (SecantSupport (ordinate f) s (u10 z) → 4*s.m*energy 1 z ≤ pairMass s z) := by
  have masspos:0 < pairMass s z:=by
    have b:0 < (s.b:ℝ):=by exact_mod_cast bp
    unfold pairMass leftMass rightMass mass;positivity
  have delta:=ordinate_gap hf zp
  have coeff:=scale_gap s zp bp
  constructor
  · intro peak
    have v:=peak (u10 z) (by unfold u10;positivity)
    rw [delta,coeff] at v
    linarith only [(le_div_iff₀ masspos).mp v]
  · intro peak
    have v:=peak (u01 z) (by unfold u01;positivity)
    rw [mul_comm (weight s (u01 z)),show u01 z-u10 z= -(u10 z-u01 z) by ring,mul_neg,coeff] at v
    have z:s.m*energy 1 z/pairMass s z ≤ 1/4:=by linarith only [v,delta]
    linarith only [(div_le_iff₀ masspos).mp z]
end MinkowskiSeparation.MixedGrowth.Chords.Swap
end

section
-- EventualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Swaps MinkowskiSeparation.Jump
noncomputable def cellAt (x:ℝ) (n:ℕ) : Box:=mesh n (address x n)
noncomputable def tailAt (x:ℝ) (n:ℕ) : ℝ:=param (cellAt x (n+2)) x
def swapConditions (x:ℝ) : Prop :=
  ∃ T:ℕ,∀ n≥T,let s:=cellAt x n;let z:=tailAt x n
    0< z ∧ (bit x n=false → bit x (n+1)=true → pairMass s z≤4*s.m*energy 1 z) ∧
    (bit x n=true → bit x (n+1)=false → 4*s.m*energy 1 z≤ pairMass s z)
theorem peak_conditions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x) :
    swapConditions x := by
  obtain ⟨T,support⟩:=eventual_secants hf unit fx nd peak
  refine ⟨T,?_⟩
  intro n late
  let s:=cellAt x n
  let z:=tailAt x n
  let w:=digitsMatrix (bit x) n 2
  obtain ⟨_,_,sec⟩:=support n late
  obtain ⟨zp,ray_,_⟩:=support (n+2) (by omega)
  change 0 < z at zp
  change SecantSupport (ordinate f) s (param s x) at sec
  have hit:w.act s=cellAt x (n+2):=matrix_fits unit.1 n 2
  have bp:0 < s.b:=positive n (address x n)
  have dp:0 < (s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  have far:0 < (w.act s).b:=by rw [hit];exact positive _ _
  have interior:0 < (s.c:ℝ)-s.d*x:=by
    have right: x < (s.c:ℝ)/s.d:=(fixed_interior hf unit fx nd n).2.2
    linarith only [(lt_div_iff₀ dp).mp right]
  have id:=param_transport (s:=s) (w:=w) (x:=x) zp.le far interior (by rw [hit];exact ray_)
  change 0 < z ∧ _ ∧ _
  refine ⟨zp,?_,?_⟩
  · intro a b
    have eq:w=lbit.merge rbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,lbit]
    rw [eq] at id
    have e:param s x=u01 z:=by
      apply (eq_div_iff (by dsimp[u01];positivity : 2+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).1 sec
  · intro a b
    have eq:w=rbit.merge lbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,rbit]
    rw [eq] at id
    have e:param s x=u10 z:=by
      apply (eq_div_iff (by positivity : 1+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).2 sec
end MinkowskiSeparation.MixedGrowth.Chords.Swap
end

section
-- PeakSwapTransport
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
def boxRow (s:Box):V:=(s.b,s.d)
theorem boxrow_act (s:Box) (w:Word):boxRow (w.act s)=rowWord (boxRow s) w:=by
  apply Prod.ext <;> simp [boxRow,Word.act,rowWord]
theorem homogeneous_swap (s:Box) {u:V} {z:ℝ} (xp:0<(u.1:ℝ)) (coord:(u.1:ℝ)*z=u.2):
    (productPair (boxRow s) u A B:ℝ)=(u.1:ℝ)^2*pairMass s z ∧
    (Q u:ℝ)=(u.1:ℝ)^2*energy 1 z:=by
  obtain ⟨a,b⟩:=u
  change (a:ℝ)*z=b at coord
  constructor
  · dsimp [productPair,pair,boxRow,applyWord,A,B,lbit,rbit,Word.merge,pairMass,leftMass,rightMass,mass]
    push_cast;rw [←coord];ring
  · dsimp [Q,energy];push_cast;rw [←coord];ring
def orderAt (s:Box) (u:V) (d:Bool):Prop:=
  if d then 4*(s.m:ℝ≥0)*Q u ≤ productPair (boxRow s) u A B
  else productPair (boxRow s) u A B ≤ 4*(s.m:ℝ≥0)*Q u
theorem homogeneous_conditions {x:ℝ} (sw:swapConditions x):
    ∃ N:ℕ,∀ n≥N,∀ u:V,0<(u.1:ℝ) → (u.1:ℝ)*tailAt x n=u.2 →
    bit x (n+1)=!(bit x n) → orderAt (cellAt x n) u (bit x n):=by
  obtain ⟨N,ok⟩:=sw
  refine ⟨N,?_⟩
  intro n late u xp chart diff
  let s:=cellAt x n
  let z:=tailAt x n
  have ⟨_,lo,hi⟩:=ok n late
  have ⟨mass_,eng⟩:=homogeneous_swap s xp chart
  have p:0≤(u.1:ℝ)^2:=sq_nonneg _
  cases bit_:bit x n with
  | false=>
    have h:=lo bit_ (by simpa [bit_] using diff)
    change pairMass s z ≤ 4*s.m*energy 1 z at h
    change (productPair (boxRow s) u A B) ≤ 4*(s.m:ℝ≥0)*Q u
    apply NNReal.coe_le_coe.mp
    push_cast;rw [mass_,eng]
    nlinarith only [mul_le_mul_of_nonneg_left h p]
  | true=>
    have h:=hi bit_ (by simpa [bit_] using diff)
    change 4*s.m*energy 1 z ≤ pairMass s z at h
    change 4*(s.m:ℝ≥0)*Q u ≤ productPair (boxRow s) u A B
    apply NNReal.coe_le_coe.mp
    push_cast;rw [mass_,eng]
    nlinarith only [mul_le_mul_of_nonneg_left h p]
theorem digits_join (s:ℕ→Bool) (n a b:ℕ):
    digitsMatrix s n (a+b)=(digitsMatrix s n a).merge (digitsMatrix s (n+a) b):=by
  induction b with
  | zero=>simp [digitsMatrix,unit_right]
  | succ b ih=>rw [Nat.add_succ,digitsMatrix,ih,digitsMatrix,assoc_word,Nat.add_assoc]
theorem digits_two (s:ℕ→Bool) (n:ℕ) (dif:s (n+1)=!(s n)):
    digitsMatrix s n 2=if s n then B else A:=by
  cases h:s n <;> simp [A,B,digitsMatrix,h,dif,unit_left]
theorem transport_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ):
    let w:=digitsMatrix (bit x) n k
    let z:=param (cellAt x (n+k)) x
    factor w z*param (cellAt x n) x=numer w z:=by
  let s:=cellAt x n
  let w:=digitsMatrix (bit x) n k
  let t:=cellAt x (n+k)
  have hit:w.act s=t:=matrix_fits un.1 n k
  have I:=fixed_interior hf un fx nd (n+k)
  have bp:0<t.b:=positive _ _
  have dp:0<t.d:=positive (n+k) (address x (n+k)+1)
  obtain ⟨zp,pos⟩:=param_at_point (s:=t) bp dp I.2.1 I.2.2
  have upper:x<(s.c:ℝ)/s.d:=(fixed_interior hf un fx nd n).2.2
  have dns:0<(s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  exact param_transport zp.le (by rw [hit];exact bp)
    (sub_pos.mpr (by simpa [mul_comm] using (lt_div_iff₀ dns).mp upper)) (by rw [hit];exact pos)
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- PeakTwoSwapOrder
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
def swapWord (b:Bool):Word:=if b then B else A
theorem peak_order (s:Box) (v:Word) (u:V) (d:Bool) (sp:0<s.m):
    let S:=swapWord d
    let T:=swapWord (!d)
    let w:=S.merge v
    let f:=applyWord (v.merge T) u
    let l:=boxRow s
    orderAt s f d → orderAt (w.act s) u (!d) →
    if d then top v S T u l ≤ (w.m:ℝ≥0)*bottom v T u l
    else (w.m:ℝ≥0)*bottom v T u l ≤ top v S T u l:=by
  dsimp only
  have rp:0<4*(s.m:ℝ≥0):=by exact mul_pos (by norm_num) (by exact_mod_cast sp)
  cases d
  · have both:=(two_swaps v A B u (boxRow s) (b:=((A.merge v).m:ℝ≥0)) rp).1
    simp only [swapWord,Bool.false_eq_true,if_false,Bool.not_false,if_true,orderAt,boxrow_act]
    intro a b
    apply both a
    dsimp only [Word.act] at b
    push_cast at b
    convert b using 1 <;> ring
  · have both:=(two_swaps v B A u (boxRow s) (b:=((B.merge v).m:ℝ≥0)) rp).2
    simp only [swapWord,if_true,Bool.not_true,Bool.false_eq_true,if_false,orderAt,boxrow_act]
    intro a b
    have sym (l u:V):productPair l u B A=productPair l u A B:=mul_comm _ _
    rw [sym,sym] at both
    apply both a
    dsimp only [Word.act] at b
    push_cast at b
    convert b using 1 <;> ring
def finalTail (x:ℝ) (n d:ℕ):V:=(1,(tailAt x (n+(2+d))).toNNReal)
theorem contact_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun z=>f z-z) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let t:=swapWord (!b)
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b →
      if b then top v (swapWord b) t u l ≤ (2:ℝ≥0)^(2+d)*bottom v t u l
      else (2:ℝ≥0)^(2+d)*bottom v t u l ≤ top v (swapWord b) t u l:=by
  obtain ⟨N,ok⟩:=homogeneous_conditions (peak_conditions hf un fx nd peak)
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  let m:=n+(2+d)
  let b:=bit x n
  let s:=cellAt x n
  let v:=digitsMatrix (bit x) (n+2) d
  let S:=swapWord b
  let T:=swapWord (!b)
  let u:=finalTail x n d
  intro first second last
  have sec:bit x (m+1)=!(bit x m):=by rw [second];simpa [b] using last
  have left:digitsMatrix (bit x) n (2+d)=S.merge v:=by
    rw [digits_join,digits_two _ _ first];rfl
  have right:digitsMatrix (bit x) (n+2) (d+2)=v.merge T:=by
    rw [digits_join,show n+2+d=m by dsimp [m];omega,digits_two _ _ sec,second];rfl
  have cell:(S.merge v).act s=cellAt x m:=by rw [←left];exact matrix_fits un.1 n (2+d)
  have scale_:(S.merge v).m=2^(2+d):=by rw [←left];exact (matrix_scale _ _ _).2
  have I:=fixed_interior hf un fx nd (m+2)
  have pos:0<tailAt x m:=(param_at_point (s:=cellAt x (m+2)) (positive _ _)
    (positive (m+2) (address x (m+2)+1)) I.2.1 I.2.2).1
  have uy:(u.2:ℝ)=tailAt x m:=Real.coe_toNNReal _ pos.le
  have ux:(u.1:ℝ)=1:=rfl
  have middle:=transport_chart hf un fx nd (n+2) (d+2)
  dsimp only at middle
  rw [right,show n+2+(d+2)=m+2 by dsimp [m];omega] at middle
  let F:=applyWord (v.merge T) u
  have fa:(F.1:ℝ)=factor (v.merge T) (tailAt x m):=by
    dsimp only [F,applyWord,factor];push_cast;rw [ux,uy,mul_one]
  have fb:(F.2:ℝ)=numer (v.merge T) (tailAt x m):=by
    dsimp only [F,applyWord,numer];push_cast;rw [ux,uy,mul_one]
  have a:0<(v.merge T).a:=by rw [←right];exact (matrix_scale _ _ _).1
  have fp:0<(F.1:ℝ):=by
    rw [fa];unfold factor
    have ap:0<((v.merge T).a:ℝ):=by exact_mod_cast a
    exact add_pos_of_pos_of_nonneg ap (mul_nonneg (Nat.cast_nonneg _) pos.le)
  have one:=ok n late F fp (by rw [fa,fb];exact middle) first
  have two:=ok m (by dsimp [m];omega) u (by rw [ux];norm_num) (by rw [ux,uy,one_mul]) sec
  rw [second,←cell] at two
  have cmp:=peak_order s v u b (Nat.two_pow_pos n) one two
  change (if b then top v S T u (boxRow s) ≤ ((S.merge v).m:ℝ≥0)*bottom v T u (boxRow s)
     else ((S.merge v).m:ℝ≥0)*bottom v T u (boxRow s) ≤ top v S T u (boxRow s)) at cmp
  rw [scale_,Nat.cast_pow,Nat.cast_ofNat] at cmp
  exact cmp
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- ContactTraceMargin
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
theorem merge_positive {a b:Word} (h:0<a.a) (k:0<b.a):0<(a.merge b).a:=
  Nat.add_pos_left (Nat.mul_pos h k) _
theorem bottom_pos {v t:Word} {u l:V} (vp:0<v.a) (tp:0<t.a) (ux:0<u.1) (lx:0<l.1):
    0<bottom v t u l:=by
  have a:0<(sandwich t v).a:=merge_positive (merge_positive tp vp) tp
  have A:0<((sandwich t v).a:ℝ≥0):=by exact_mod_cast a
  have c:0<(applyWord (sandwich t v) u).1:=add_pos_of_pos_of_nonneg (mul_pos A ux) zero_le
  have e:0<Q (applyWord Jump.unit u):=by
    have id:applyWord Jump.unit u=u:=by ext <;> simp [applyWord,Jump.unit]
    rw [id];unfold Q
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos ux) zero_le) zero_le
  exact mul_pos e (add_pos_of_pos_of_nonneg (mul_pos lx c) zero_le)
theorem margin_of_order {u l e:V} {v s t:Word} {h g lam scale_:ℝ≥0}
    (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    (eig:applyWord (v.merge t) e=scaled lam e)
    (refpos:0<bottom v t e e.swap) (pos:0<bottom v t u l)
    (hu:cone h e u) (hl:cone g e.swap l):
    (top v s t u l ≤ scale_*bottom v t u l → lam^2 ≤ h^3*g*scale_) ∧
    (scale_*bottom v t u l ≤ top v s t u l → scale_ ≤ h^3*g*lam^2):=by
  obtain ⟨hi,lo⟩:=palindromic_bounds pal op eig refpos hu hl
  have test:=strict_tests (b:=scale_) pos hi lo
  exact ⟨fun a=>le_of_not_gt (fun bad=>(not_lt_of_ge a) (test.2 bad)),
    fun a=>le_of_not_gt (fun bad=>(not_lt_of_ge a) (test.1 bad))⟩
theorem contact_margin {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun z=>f z-z) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let t:=swapWord (!b)
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b → v.a=v.d →
      ∀ z lam h g:ℝ≥0,0<z → applyWord (v.merge t) (1,z)=scaled lam (1,z) →
        cone h (1,z) u → cone g (z,1) l →
        if b then lam^2 ≤ h^3*g*(2:ℝ≥0)^(2+d) else (2:ℝ≥0)^(2+d) ≤ h^3*g*lam^2:=by
  obtain ⟨N,good⟩:=contact_order hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  intro first second last pal z lam h g zp eig hu hl
  let b:=bit x n
  let v:=digitsMatrix (bit x) (n+2) d
  let t:=swapWord (!b)
  let u:=finalTail x n d
  let l:=boxRow (cellAt x n)
  have op:(swapWord b=A ∧ t=B) ∨ (swapWord b=B ∧ t=A):=by
    dsimp [t];cases b <;> simp [swapWord]
  have vp:0<v.a:=(matrix_scale _ _ _).1
  have tp:0<t.a:=by dsimp [t,swapWord];split <;> decide
  have lx:0<l.1:=by change 0<((cellAt x n).b:ℝ≥0);exact_mod_cast positive n (address x n)
  have pos:=bottom_pos (u:=u) (l:=l) vp tp (show 0<u.1 from zero_lt_one) lx
  have refpos:=bottom_pos (u:=(1,z)) (l:=(z,1)) vp tp (show (0:ℝ≥0)<1 from zero_lt_one) zp
  have cmp:=margin_of_order (scale_:=(2:ℝ≥0)^(2+d)) pal op eig refpos pos hu hl
  have ord:=good n late d first second last
  cases dir:bit x n <;> simp only [dir,Bool.false_eq_true,if_false,if_true] at ord ⊢
  · exact cmp.2 (by simpa [b,t,dir] using ord)
  · exact cmp.1 (by simpa [b,t,dir] using ord)
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- CommonPrefixSwapRays
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
theorem scaled_cone {e u:V} {h:ℝ≥0} (co:cone h e u) {s t:ℝ≥0} (sp:0<s) (tp:0<t):
    cone h (scaled s e) (scaled t u):=by
  obtain ⟨k,kp,lo,hi⟩:=co
  let c:=t*k/s
  have eq:c*s=t*k:=div_mul_cancel₀ _ sp.ne'
  have sl (x:ℝ≥0):c*(s*x)=t*(k*x):=by rw [←mul_assoc,eq,mul_assoc]
  have su (x:ℝ≥0):(h*c)*(s*x)=t*((h*k)*x):=by calc
    (h*c)*(s*x)=h*(c*s)*x:=by ring
    _=t*((h*k)*x):=by rw [eq];ring
  refine ⟨c,div_pos (mul_pos tp kp) sp,?_,?_⟩
  · constructor
    · change c*(s*e.1) ≤ t*u.1;rw [sl];exact mul_le_mul_of_nonneg_left lo.1 zero_le
    · change c*(s*e.2) ≤ t*u.2;rw [sl];exact mul_le_mul_of_nonneg_left lo.2 zero_le
  · constructor
    · change t*u.1 ≤ (h*c)*(s*e.1);rw [su];exact mul_le_mul_of_nonneg_left hi.1 zero_le
    · change t*u.2 ≤ (h*c)*(s*e.2);rw [su];exact mul_le_mul_of_nonneg_left hi.2 zero_le
theorem normalize_image (w:Word) (z:V) (a:0<w.a) (x:0<z.1):
    ∃ t:ℝ≥0,0<t ∧ applyWord w z=scaled t (1,wordRay w (z.2/z.1)):=by
  let s:ℝ≥0:=w.a+w.c*(z.2/z.1)
  have ap:0<(w.a:ℝ≥0):=by exact_mod_cast a
  have sp:0<s:=add_pos_of_pos_of_nonneg ap zero_le
  have factor (b d:ℝ≥0):z.1*(b+d*(z.2/z.1))=b*z.1+d*z.2:=by field_simp [x.ne']
  refine ⟨z.1*s,mul_pos x sp,?_⟩
  apply Prod.ext
  · change _=z.1*s*1;rw [mul_one];exact (factor _ _).symm
  · change (w.b:ℝ≥0)*z.1+w.d*z.2=(z.1*s)*((w.b+w.d*(z.2/z.1))/s)
    rw [mul_assoc,mul_div_cancel₀ _ sp.ne']
    exact (factor _ _).symm
def coneWidth (w:Word):ℝ≥0:=1+1/((w.b:ℝ≥0)*w.c)
theorem common_prefix_exact {w:Word} (low:Floor 1 w) (det:determinant w=1)
    {u e:V} (up:0<u.1) (ep:0<e.1):
    cone (coneWidth w) (applyWord w e) (applyWord w u):=by
  obtain ⟨a,b,c,_⟩:=low
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:(w.a:ℕ)*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  obtain ⟨t,tp,T⟩:=normalize_image w u a up
  obtain ⟨s,sp,S⟩:=normalize_image w e a ep
  rw [S,T]
  exact scaled_cone (diameter_ray (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast c) (by exact_mod_cast eq) _ _) sp tp
theorem common_prefix {w:Word} {k:ℕ} (low:Floor (2^k) w) (det:determinant w=1)
    {u e:V} (up:0<u.1) (ep:0<e.1):
    cone (distortion k) (applyWord w e) (applyWord w u):=by
  have ap:0<w.a:=(Nat.two_pow_pos k).trans_le low.1
  obtain ⟨t,tp,T⟩:=normalize_image w u ap up
  obtain ⟨s,sp,S⟩:=normalize_image w e ap ep
  rw [S,T]
  exact scaled_cone (word_cone low det _ _) sp tp
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- IntegerSwapMargins
namespace MinkowskiSeparation.Swaps.Distortion
def traceTest (area tr L:ℕ) (up:Bool):Bool:=
  let a:=area^4
  let b:=(area+1)^4
  let N:=if up then 2^L*b else 2^L*a
  let D:=if up then a else b
  decide (D ≤ N ∧ if up then (N+D)^2<N*D*tr^2 else N*D*tr^2<(N+D)^2)
theorem rational_trace_test {N D tr:ℕ} {lam:ℝ} (dp:0<D) (fit:D≤N)
    (lp:1<lam) (eig:lam^2+1=(tr:ℝ)*lam):
    ((N+D)^2 < N*D*tr^2 ↔ (N:ℝ)/D < lam^2) ∧
    (N*D*tr^2 < (N+D)^2 ↔ lam^2 < (N:ℝ)/D):=by
  have dp':0<(D:ℝ):=by exact_mod_cast dp
  have one:1 ≤ (N:ℝ)/D:=(one_le_div dp').mpr (by exact_mod_cast fit)
  obtain ⟨low,high⟩:=trace_margin eig lp one
  constructor
  · rw [←high]
    have bridge:(((N:ℝ)/D+1)^2 < ((N:ℝ)/D)*(tr:ℝ)^2) ↔
        ((N:ℝ)+D)^2 < N*D*(tr:ℝ)^2:=by
      rw [show (N:ℝ)/D+1=((N:ℝ)+D)/D by field_simp,div_pow,div_mul_eq_mul_div]
      rw [div_lt_div_iff₀ (sq_pos_of_pos dp') dp']
      calc ((N:ℝ)+D)^2*D < N*(tr:ℝ)^2*(D:ℝ)^2 ↔
           ((N:ℝ)+D)^2*D < (N*D*(tr:ℝ)^2)*D:=by ring_nf
           _ ↔ _:=mul_lt_mul_iff_left₀ dp'
    rw [bridge];norm_cast
  · rw [←low]
    have bridge:(((N:ℝ)/D)*(tr:ℝ)^2 < ((N:ℝ)/D+1)^2) ↔
        N*D*(tr:ℝ)^2 < ((N:ℝ)+D)^2:=by
      rw [show (N:ℝ)/D+1=((N:ℝ)+D)/D by field_simp,div_pow,div_mul_eq_mul_div]
      rw [div_lt_div_iff₀ dp' (sq_pos_of_pos dp')]
      calc N*(tr:ℝ)^2*(D:ℝ)^2 < ((N:ℝ)+D)^2*D ↔
           (N*D*(tr:ℝ)^2)*D < ((N:ℝ)+D)^2*D:=by ring_nf
           _ ↔ _:=mul_lt_mul_iff_left₀ dp'
    rw [bridge];norm_cast
theorem traceTest_sound {area tr L:ℕ} (ap:0<area) {lam:ℝ} (lp:1<lam) (eig:lam^2+1=(tr:ℝ)*lam) (up:Bool)
    (hit:traceTest area tr L up=true):
    let q:ℝ:=(1+1/(area:ℝ))^4
    if up then q*2^L < lam^2 else q*lam^2 < 2^L:=by
  have pos:0<(area:ℝ):=by exact_mod_cast ap
  have add:0<(area:ℝ)+1:=by positivity
  have q:(1+1/(area:ℝ))^4=((area:ℝ)+1)^4/(area:ℝ)^4:=by rw [←div_pow];congr 1;field_simp
  cases up
  · simp only [traceTest,Bool.false_eq_true,if_false,decide_eq_true_eq] at hit
    have e:=(rational_trace_test (by positivity) hit.1 lp eig).2.mp hit.2
    simp only [Bool.false_eq_true,if_false,q]
    push_cast at e
    have h:=(lt_div_iff₀ (pow_pos add 4)).mp e
    rw [div_mul_eq_mul_div,div_lt_iff₀ (pow_pos pos 4)]
    linarith only [h]
  · simp only [traceTest,if_true,decide_eq_true_eq] at hit
    have e:=(rational_trace_test (by positivity) hit.1 lp eig).1.mp hit.2
    simp only [if_true,q]
    push_cast at e
    convert e using 1 <;> ring
end MinkowskiSeparation.Swaps.Distortion
end

section
-- ForbiddenContactTrace
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
theorem digit_diagonals (s:ℕ→Bool) (n k:ℕ):
    0<(digitsMatrix s n k).a ∧ 0<(digitsMatrix s n k).d ∧ determinant (digitsMatrix s n k)=1:=by
  induction k with
  | zero=>simp [digitsMatrix,Jump.unit,determinant]
  | succ k ih=>
    rw [digitsMatrix,determinant_merge,ih.2.2,one_mul]
    cases h:s (n+k) <;> simp [lbit,rbit,determinant,Word.merge] <;> omega
theorem pair_floor {v:Word} (ap:0<v.a) (dp:0<v.d) (b:Bool):
    Floor 1 (v.merge (swapWord b)):=by
  cases b <;> simp [Floor,swapWord,A,B,Word.merge,lbit,rbit] <;> omega
theorem contact_trace_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let w:=v.merge (swapWord (!b))
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b → v.a=v.d →
      ∃ z lam:ℝ≥0,0<z ∧ 1<lam ∧ applyWord w (1,z)=scaled lam (1,z) ∧
        ∀ area:ℕ,0<area → let h:ℝ≥0:=1+1/(area:ℝ≥0)
          cone h (1,z) u → cone h (z,1) l → traceTest area (w.a+w.d) (2+d) b=false:=by
  obtain ⟨N,good⟩:=contact_margin hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  intro first second last pal
  let b:=bit x n
  let v:=digitsMatrix (bit x) (n+2) d
  let t:=swapWord (!b)
  let w:=v.merge t
  have ⟨vp,dp,det⟩:=digit_diagonals (bit x) (n+2) d
  have td:determinant t=1:=by dsimp [t,swapWord];split <;> decide
  have wd:determinant w=1:=by dsimp [w];rw [determinant_merge,det,td,mul_one]
  obtain ⟨z,lam,zp,lp,eig,tr⟩:=positive_eigen w (pair_floor vp dp (!b)) wd
  refine ⟨z,lam,zp,lp,eig,?_⟩
  intro area ap
  intro hu hl
  have bound:=good n late d first second last pal z lam _ _ zp eig hu hl
  change (if b then lam^2 ≤ (1+1/(area:ℝ≥0))^3*(1+1/area)*(2:ℝ≥0)^(2+d)
     else (2:ℝ≥0)^(2+d) ≤ (1+1/(area:ℝ≥0))^3*(1+1/area)*lam^2) at bound
  rw [←pow_succ] at bound
  change traceTest area (w.a+w.d) (2+d) b=false
  by_contra! fail
  have hit:traceTest area (w.a+w.d) (2+d) b=true:=Bool.eq_true_of_not_eq_false fail
  have tr':(lam:ℝ)^2+1=((w.a+w.d:ℕ):ℝ)*lam:=by exact_mod_cast tr
  have bad:=traceTest_sound ap (by exact_mod_cast lp : 1<(lam:ℝ)) tr' b hit
  cases dir:b <;> simp only [dir, Bool.false_eq_true,if_false,if_true] at bad bound
  · exact (not_lt_of_ge (show (2:ℝ)^(2+d) ≤ (1+1/(area:ℝ))^4*(lam:ℝ)^2 by exact_mod_cast bound)) bad
  · exact (not_lt_of_ge (show (lam:ℝ)^2 ≤ (1+1/(area:ℝ))^4*(2:ℝ)^(2+d) by exact_mod_cast bound)) bad
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- MatchedExteriorDirections
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
def behind (w:Word) (u:V):Prop:=∃ v:V,∃ t:ℝ≥0,0<v.1 ∧ 0<t ∧ applyWord w v=scaled t u
theorem scaled_inverse (s:ℝ≥0) (sp:0<s) (e:V):scaled s⁻¹ (scaled s e)=e:=by
  apply Prod.ext <;> dsimp [scaled] <;> rw [←mul_assoc,inv_mul_cancel₀ sp.ne',one_mul]
theorem behind_cone {w:Word} {u e:V} (low:Floor 1 w) (det:determinant w=1)
    (U:behind w u) (E:behind w e):cone (coneWidth w) e u:=by
  obtain ⟨v,t,vp,tp,eq⟩:=U
  obtain ⟨k,s,kp,sp,eq'⟩:=E
  have co:=common_prefix_exact low det vp kp
  rw [eq,eq'] at co
  have final:=scaled_cone co (inv_pos.mpr sp) (inv_pos.mpr tp)
  rwa [scaled_inverse s sp,scaled_inverse t tp] at final
theorem behind_eigen {W C D:Word} {e:V} {lam:ℝ≥0} (mat:W=C.merge D) (dp:0<D.a) (ep:0<e.1) (lp:0<lam)
    (eig:applyWord W e=scaled lam e):behind C e:=by
  refine ⟨applyWord D e,lam,add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast dp : 0<(D.a:ℝ≥0)) ep) zero_le,lp,?_⟩
  simpa [mat,apply_merge] using eig
def tailVec (x:ℝ) (n:ℕ):V:=(1,(param (cellAt x n) x).toNNReal)
theorem tail_positive {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):0<param (cellAt x n) x:=by
  have I:=fixed_interior hf un fx nd n
  exact (param_at_point (s:=cellAt x n) (positive n _) (positive n (address x n+1)) I.2.1 I.2.2).1
theorem behind_future {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ):
    behind (digitsMatrix (bit x) n k) (tailVec x n):=by
  let w:=digitsMatrix (bit x) n k
  let e:=tailVec x (n+k)
  let a:ℝ≥0:=w.a+w.c*e.2
  have ap:0<(w.a:ℝ≥0):=by exact_mod_cast (matrix_scale (bit x) n k).1
  have uy:(e.2:ℝ)=param (cellAt x (n+k)) x:=Real.coe_toNNReal _ (tail_positive hf un fx nd _).le
  have z:(↑(tailVec x n).2:ℝ)=param (cellAt x n) x:=Real.coe_toNNReal _ (tail_positive hf un fx nd _).le
  refine ⟨e,a,zero_lt_one,add_pos_of_pos_of_nonneg ap zero_le,?_⟩
  apply Prod.ext
  · change (w.a:ℝ≥0)*1+w.c*e.2=a*1;simp [a]
  · apply NNReal.eq
    have h:=transport_chart hf un fx nd n k
    change ((w.a:ℝ)+w.c*param (cellAt x (n+k)) x)*param (cellAt x n) x=
      (w.b:ℝ)+w.d*param (cellAt x (n+k)) x at h
    change (w.b:ℝ)*1+w.d*(e.2:ℝ)=((w.a:ℝ)+w.c*(e.2:ℝ))*((tailVec x n).2:ℝ)
    rw [mul_one,uy,z];exact h.symm
theorem behind_past {x:ℝ} (xp:0≤x) (n:ℕ) (w:List Bool)
    (matched:digitsMatrix (bit x) n w.length=matrixWord w.reverse):
    behind (matrixWord w) (boxRow (cellAt x (n+w.length))).swap:=by
  let l:=boxRow (cellAt x n)
  have eq:rowWord l (matrixWord w.reverse)=boxRow (cellAt x (n+w.length)):=by
    rw [←matched,←boxrow_act]
    exact congrArg boxRow (matrix_fits xp n w.length)
  have pos:0<l.swap.1:=by change 0<((cellAt x n).d:ℝ≥0);exact_mod_cast positive n (address x n+1)
  refine ⟨l.swap,1,pos,zero_lt_one,?_⟩
  have m:=reversed_row w l.swap
  rw [Prod.swap_swap,eq] at m
  have z:=congrArg Prod.swap m
  simpa [scaled,Prod.swap] using z.symm
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- EventualReturnOrdering
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Swap Set
theorem chart_image_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    ordinate f (param (cellAt x n) x)=suffixValue x n:=by
  have I:=fixed_interior hf unit fx nd n
  obtain ⟨zp,back⟩:=param_at_point (s:=cellAt x n) (positive n _) (positive n (address x n+1)) I.2.1 I.2.2
  have eq:(cellAt x n).m*f (ray (cellAt x n) (param (cellAt x n) x))=(cellAt x n).j+ordinate f (param (cellAt x n) x):=
    Chart.reach_conjugacy ⟨n,_,I.1,rfl⟩ f hf 1 _ (by norm_num) zp.le (by linarith only [zp])
  rw [back,fx] at eq
  change ((2^n:ℕ):ℝ)*x=(((address x n):ℕ):ℝ)+_ at eq
  push_cast at eq
  unfold suffixValue
  linarith only [eq]
theorem eventual_return_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃T:ℕ,∀n≥T,∀d:ℕ,let s:=cellAt x n;let t:=cellAt x (n+d);let z:=param s x;let u:=param t x
      let G:=fun r=> (weight t r/weight s r)^2
      (((2:ℝ)^d < G z) → ((2:ℝ)^d < G u) → suffixValue x n ≤ suffixValue x (n+d)) ∧
      ((G z < (2:ℝ)^d) → (G u < (2:ℝ)^d) → suffixValue x (n+d) ≤ suffixValue x n):=by
  obtain ⟨T,all_⟩:=eventual_secants hf unit fx nd peak
  refine ⟨T,fun n late d=>?_⟩
  let s:=cellAt x n
  let t:=cellAt x (n+d)
  let w:=digitsMatrix (bit x) n d
  let z:=param s x
  let u:=param t x
  have hit:w.act s=t:=matrix_fits unit.1 n d
  have scale:w.m=2^d:=(matrix_scale (bit x) n d).2
  have mpos:0<w.m:=scale ▸ Nat.two_pow_pos d
  have sp:0<s.b:=positive n _
  have tp:0<(w.act s).b:=hit ▸ positive (n+d) _
  have sm:0<s.m:=Nat.two_pow_pos n
  obtain ⟨zp,_,first⟩:=all_ n late
  obtain ⟨up,_,last⟩:=all_ (n+d) (by omega)
  change SecantSupport (ordinate f) t u at last
  rw [←hit] at last
  have ex:=order_of_expansion (w:=w) (z:=z) (u:=u) zp.le up.le sp sm tp mpos first last
  have co:=order_of_contraction (w:=w) (z:=z) (u:=u) zp.le up.le sp sm tp mpos first last
  rw [hit,scale,Nat.cast_pow,Nat.cast_ofNat] at ex co
  rw [←chart_image_at hf unit fx nd n,←chart_image_at hf unit fx nd (n+d)]
  exact ⟨fun Z U=>ordinate_increasing hf zp.le up.le (ex Z U),fun Z U=>ordinate_increasing hf up.le zp.le (co Z U)⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ForbiddenMatchedWord
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section
theorem matrix_diagonal (v:List Bool):0<(matrixWord v).a ∧ 0<(matrixWord v).d:=by
  induction v with
  | nil=>decide
  | cons b v ih=>cases b <;> simp [matrixWord,rbit,lbit,Word.merge] <;> omega
theorem forbidden_matched_word {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ n≥N,∀ ctx rest:List Bool,let v:=ctx++rest
      let d:=v.length
      let m:=n+(2+d)
      let b:=bit x n
      let C:=matrixWord ctx
      let W:=(matrixWord v).merge (swapWord (!b))
      ctx.length ≤ n → v.reverse=v → 0<C.b → 0<C.c →
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b →
      digitsMatrix (bit x) (n+2) d=matrixWord v →
      digitsMatrix (bit x) (n-ctx.length) ctx.length=matrixWord ctx.reverse →
      digitsMatrix (bit x) (m+2) ctx.length=C →
      traceTest (C.b*C.c) (W.a+W.d) (2+d) b=false:=by
  obtain ⟨N,good⟩:=contact_trace_test hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late ctx rest
  dsimp only
  intro enough pal cb cc first second last middle past future
  let v:=ctx++rest
  let d:=v.length
  let m:=n+(2+d)
  let b:=bit x n
  let t:=swapWord (!b)
  let C:=matrixWord ctx
  let W:=(matrixWord v).merge t
  let u:=finalTail x n d
  let l:=boxRow (cellAt x n)
  have dia:(digitsMatrix (bit x) (n+2) d).a=(digitsMatrix (bit x) (n+2) d).d:=by
    rw [middle];exact pal_diagonal pal
  obtain ⟨z,lam,zp,lp,ee,ok⟩:=good n late d first second last dia
  rw [middle] at ee ok
  let e:V:=(1,z)
  have det:determinant C=1:=determinant_one _
  obtain ⟨ca,cd⟩:=matrix_diagonal ctx
  have low:Floor 1 C:=⟨ca,cb,cc,cd⟩
  have ta:0<t.a:=by dsimp [t,swapWord];split <;> decide
  have overall:W=C.merge ((matrixWord rest).merge t):=by
    dsimp [W,v,C];rw [append_matrix,assoc_word]
  have E:behind C e:=behind_eigen overall (merge_positive (matrix_diagonal rest).1 ta)
    (show 0<e.1 from zero_lt_one) (zero_lt_one.trans lp) ee
  have U:behind C u:=by
    have h:=behind_future hf un fx nd (m+2) ctx.length
    rw [future] at h;exact h
  have P:behind C l.swap:=by
    have h:=behind_past un.1 (n-ctx.length) ctx past
    rw [Nat.sub_add_cancel enough] at h
    exact h
  have fcone:=behind_cone low det U E
  have pcone:=flip_cone (behind_cone low det P E)
  have width:coneWidth C=1+1/((C.b*C.c:ℕ):ℝ≥0):=by simp [coneWidth]
  rw [width] at fcone pcone
  exact ok (C.b*C.c) (Nat.mul_pos cb cc) fcone (by simpa [e] using pcone)
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- RepeatedSwapArea
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
def trN (w:Word):ℕ:=w.a+w.d
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- SmallTracePeriods
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section
theorem trace_independent (v:List Bool) (pal:v.reverse=v) (b:Bool):
    trN ((matrixWord v).merge (swapWord b))=trN ((matrixWord v).merge A):=by
  have diag:=pal_diagonal pal
  cases b <;> simp [trN,swapWord,A,B,Word.merge,lbit,rbit,diag] <;> ring
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- PeriodicForbiddenFactors
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
def reads (s:ℕ→Bool) (n:ℕ) (v:List Bool):Prop:=
  ∀ i (h:i<v.length),s (n+i)=v[i]
theorem reads_matrix {s:ℕ→Bool} {n:ℕ} {v:List Bool} (h:reads s n v):
    digitsMatrix s n v.length=matrixWord v:=by
  induction v generalizing n with
  | nil=>rfl
  | cons c v ih=>
    unfold reads at h
    have f:s n=c:=(h 0 (by simp)).trans (by rfl)
    have t:reads s (n+1) v:=by
      intro i hi
      rw [show n+1+i=n+(i+1) by omega]
      exact (h (i+1) (by simp [hi])).trans (by rfl)
    rw [show (c::v).length=1+v.length by simp [Nat.add_comm],digits_join]
    rw [ih t]
    simp [digitsMatrix,matrixWord,unit_left,f]
end MinkowskiSeparation.Swaps.Distortion
end

section
-- RotatedReturnProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump
def profileDigit (k M h t:ℤ):Bool:=decide (profile k M h (t+1)=profile k M h t)
def profileWord (k:ℤ) (M:ℕ) (h:ℤ) (d:ℕ):List Bool:=List.ofFn (fun i:Fin d=>profileDigit k M h i)
theorem profile_digit_congr {k M h v:ℤ} (mp:0 < M) (eq:h≡v [ZMOD M]) (t:ℤ):
    profileDigit k M h t=profileDigit k M v t:=by
  obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp eq
  have same (i:ℤ):profile k M v i=profile k M h i+q:=by
    unfold profile
    rw [show v+i*k=h+i*k+M*q by linarith only [hq],Int.add_mul_ediv_left _ _ mp.ne']
  simp [profileDigit,same]
theorem digit_from_offset (k M i r:ℤ):
    profileDigit k M (r*k) i=Christoffel.digit k M (i+r):=by
  unfold profileDigit profile Christoffel.digit Christoffel.count
  congr 2 <;> ring_nf
theorem profile_to_rotate {k h r:ℤ} {M:ℕ} (mp:0 < M) (eq:h≡r*k [ZMOD (M:ℤ)]):
    ∃s:ℕ,profileWord k M h M=(word k M).rotate s:=by
  let y:=r%(M:ℤ)
  have Mpos:0<(M:ℤ):=by exact_mod_cast mp
  have yz:0≤y:=Int.emod_nonneg _ Mpos.ne'
  let s:=y.toNat
  have sr:(s:ℤ)=y:=Int.toNat_of_nonneg yz
  have sm:(s:ℤ)≡r [ZMOD (M:ℤ)]:=by rw [sr];exact Int.mod_modEq .. 
  refine ⟨s,List.ext_getElem (by simp [profileWord,word]) ?_⟩
  intro i lt rt
  rw [List.getElem_rotate,word_get]
  simp only [profileWord,List.getElem_ofFn,List.length_ofFn,word]
  change profileDigit k M h i=Christoffel.digit k M (((i+s)%M:ℕ):ℤ)
  let b:ℤ:=(((i+s)%M:ℕ):ℤ)
  have mod:b≡(i:ℤ)+s [ZMOD (M:ℤ)]:=by
    dsimp[b];push_cast;exact Int.mod_modEq .. 
  have key:(b-(i:ℤ))*k≡h [ZMOD (M:ℤ)]:=by
    have sub:b-(i:ℤ)≡(s:ℤ) [ZMOD (M:ℤ)]:=by simpa using mod.sub_right (i:ℤ)
    exact ((sub.trans sm).mul_right k).trans eq.symm
  rw [profile_digit_congr Mpos key.symm,digit_from_offset]
  congr 1
  dsimp [b];ring
theorem profile_full_trace {k h r:ℤ} {M:ℕ} (mp:0 < M) (eq:h≡r*k [ZMOD (M:ℤ)]):
    trace (matrixWord (profileWord k M h M))=trace (matrixWord (word k M)):=by
  obtain ⟨s,rot⟩:=profile_to_rotate mp eq
  rw [rot,List.rotate_eq_drop_append_take_mod,append_matrix,trace_conjugate,←append_matrix,List.take_append_drop]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReturnWordTraceBridge
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion
theorem reads_profile {s:ℕ→Bool} {b d M:ℕ} {k h:ℤ}
    (all_:∀t≤d,subcounts (zeroPrefix s) b t=profile k M h t):
    reads s b (profileWord k M h d):=by
  intro i fit
  have lt:i<d:=by simpa [profileWord] using fit
  simp only [profileWord,List.getElem_ofFn]
  have diff:=zero_delta s b i
  rw [all_ (i+1) (by omega),all_ i lt.le] at diff
  push_cast at diff
  change s (b+i)=decide (profile k M h ((i:ℤ)+1)=profile k M h i)
  cases eq:s (b+i)
  · rw [eq] at diff
    simp only [Bool.false_eq_true,if_false] at diff
    simp [show profile k M h ((i:ℤ)+1)≠profile k M h i by omega]
  · rw [eq] at diff
    simp only [if_true] at diff
    simp [show profile k M h ((i:ℤ)+1)=profile k M h i by omega]
theorem shifted_digit (k M h d i:ℤ):profileDigit k M (h+d*k) i=profileDigit k M h (d+i):=by
  unfold profileDigit profile
  congr 2 <;>ring_nf
theorem profile_join {k h v:ℤ} {M d e:ℕ} (mp:0 < M)
    (match_:v≡h+(d:ℤ)*k [ZMOD (M:ℤ)]):
    profileWord k M h (d+e)=profileWord k M h d++profileWord k M v e:=by
  apply List.ext_getElem
  · simp [profileWord]
  · intro i left _
    by_cases early:i<d
    · rw [List.getElem_append_left (by simpa [profileWord] using early)]
      simp [profileWord]
    · rw [List.getElem_append_right (by simpa [profileWord] using (Nat.le_of_not_gt early))]
      simp only [profileWord,List.getElem_ofFn,List.length_ofFn]
      rw [profile_digit_congr (by exact_mod_cast mp) match_,shifted_digit]
      congr 1
      rw [Nat.cast_sub (by omega : d ≤ i)]
      ring
theorem actual_profile_matrix {s:ℕ→Bool} {b d M:ℕ} {k h:ℤ}
    (all_:∀t≤d,subcounts (zeroPrefix s) b t=profile k M h t):
    digitsMatrix s b d=matrixWord (profileWord k M h d):=by
  simpa only [profileWord,List.length_ofFn] using reads_matrix (reads_profile all_)
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FareyLoopTraceIdentities
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump
theorem profile_prefix_eq {k a h g:ℤ} {L m d:ℕ}
    (agree:∀t:ℕ,t≤d → profile k L h t=profile a m g t):
    profileWord k L h d=profileWord a m g d:=by
  apply List.ext_getElem
  · simp [profileWord]
  · intro i hi _
    have il:i<d:=by simpa [profileWord] using hi
    simp only [profileWord,List.getElem_ofFn,profileDigit]
    have next:=agree (i+1) (by omega)
    push_cast at next
    rw [next,agree i il.le]
theorem loop_trace_identities {α:ℝ} (v:FareyBracket α)
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m+v.n:ℕ)) (mh:2≤v.m):
    let k:=v.a+v.b;let L:=v.m+v.n
    let U:=matrixWord (profileWord k L k v.m)
    let D:=matrixWord (profileWord k L (k-1) v.n)
    trace U=trace (matrixWord (word v.a v.m)) ∧
    trace D=trace (matrixWord (word v.b v.n)) ∧
    trace (U.merge D)=trace (matrixWord (word k L)) ∧
    trace (D.merge U)=trace (matrixWord (word k L)):=by
  intro k L U D
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  have mp:(0:ℤ)<v.m:=by exact_mod_cast v.mp
  have np:(0:ℤ)<v.n:=by exact_mod_cast v.np
  have LL:0<L:=by dsimp[L];omega
  have up:profileWord k L k v.m=profileWord v.a v.m (v.a-1) v.m:=by
    apply profile_prefix_eq
    intro t ht
    have cut:=prefix_upper v.det mp np (h:=(t:ℤ)+1) (by positivity) (by omega)
    change (k+(t:ℤ)*k)/(L:ℤ)=((v.a-1)+(t:ℤ)*v.a)/v.m
    rw [show k+(t:ℤ)*k=((t:ℤ)+1)*k by ring,show v.a-1+(t:ℤ)*v.a=((t:ℤ)+1)*v.a-1 by ring,len]
    exact cut
  have down:profileWord k L (k-1) v.n=profileWord v.b v.n v.b v.n:=by
    apply profile_prefix_eq
    intro t ht
    have copy:=((short_collision kp kl det (h:=k-1) (g:=k) (by omega) (by omega) kp.le kl (by omega)).mpr ⟨rfl,rfl⟩) t (by positivity) (by dsimp [L];omega)
    rw [copy]
    have cut:=prefix_lower v.det mp np (h:=(t:ℤ)+1) (by positivity) (by omega)
    change (k+(t:ℤ)*k)/(L:ℤ)=(v.b+(t:ℤ)*v.b)/v.n
    rw [show k+(t:ℤ)*k=((t:ℤ)+1)*k by ring,show v.b+(t:ℤ)*v.b=((t:ℤ)+1)*v.b by ring,len]
    exact cut
  have phaseU:v.a-1≡(1-(v.n:ℤ))*v.a [ZMOD (v.m:ℤ)]:=Int.modEq_iff_dvd.mpr ⟨-v.b,by linear_combination -v.det⟩
  have join:k-1≡k+(v.m:ℤ)*k [ZMOD (L:ℤ)]:=Int.modEq_iff_dvd.mpr ⟨v.a,by linear_combination det⟩
  have mixed:trace (U.merge D)=trace (matrixWord (word k L)):=by
    dsimp only [U,D]
    rw [←append_matrix,←profile_join LL join]
    exact profile_full_trace LL (r:=1) (by simp)
  refine ⟨?_,?_,mixed,(trace_conjugate D U).trans mixed⟩
  · dsimp only [U];rw [up];exact profile_full_trace v.mp phaseU
  · dsimp only [D];rw [down];exact profile_full_trace v.np (r:=1) (by simp)
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReturnConeAttraction
namespace MinkowskiSeparation.ReturnGap
open Set Filter
open scoped Topology
noncomputable def distanceOutside (l h x:ℝ):ℝ:=max 0 (max (l-x) (x-h))
theorem distance_nonneg (l h x:ℝ):0 ≤ distanceOutside l h x:=le_max_left ..
theorem distance_zero {l h x:ℝ}:distanceOutside l h x=0 ↔ x∈Icc l h:=by
  simp only [distanceOutside,max_eq_left_iff,max_le_iff,sub_nonpos,Set.mem_Icc]
theorem contracts_to_interval {l h p x t:ℝ} (pIn:p∈Icc l h) (tp:0 ≤ t) (small:t ≤ 1/2):
    distanceOutside l h ((1-t)*p+t*x) ≤ distanceOutside l h x/2:=by
  let D:=distanceOutside l h x
  have pos:0 ≤ D:=distance_nonneg .. 
  have a:l-x ≤ D:=(le_max_left ..).trans (le_max_right ..)
  have b:x-h ≤ D:=(le_max_right ..).trans (le_max_right ..)
  have tu:0 ≤ 1-t:=by linarith
  have upper:=mul_le_mul_of_nonneg_right small pos
  change max 0 (max _ _) ≤ D/2
  refine max_le (by linarith) (max_le ?_ ?_)
  · nlinarith only [mul_nonneg tu (sub_nonneg.mpr pIn.1),mul_le_mul_of_nonneg_left a tp,upper]
  · nlinarith only [mul_nonneg tu (sub_nonneg.mpr pIn.2),mul_le_mul_of_nonneg_left b tp,upper]
theorem backwards_in_cone {l h:ℝ} {x:ℕ→ℝ} {B:ℝ} (bounded:∀ n,distanceOutside l h (x n) ≤ B)
    (step:∀ n,distanceOutside l h (x n) ≤ distanceOutside l h (x (n+1))/2):
    ∀ n,x n∈Icc l h:=by
  intro n
  have iter (k:ℕ):2^k*distanceOutside l h (x n) ≤ distanceOutside l h (x (n+k)):=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ,←Nat.add_assoc]
      have v:=step (n+k)
      linarith only [ih,v]
  apply distance_zero.mp
  apply le_antisymm _ (distance_nonneg ..)
  by_contra! nonzero
  obtain ⟨k,hu⟩:=pow_unbounded_of_one_lt (B/distanceOutside l h (x n)) (by norm_num : (1:ℝ) < 2)
  have high: B < (2:ℝ)^k*distanceOutside l h (x n):=(div_lt_iff₀ nonzero).mp hu
  exact (not_lt_of_ge ((iter k).trans (bounded (n+k)))) high
theorem positive_mobius_step {a b c d p z A:ℝ} (det:a*d-b*c=1) (pos:0 ≤ z)
    (ap:1 ≤ a) (cp:0 ≤ c) (large:3 ≤ A) (ev1:a+c*p=A) (ev2:b+d*p=A*p):
    ∃ s∈Icc (0:ℝ) (1/2), (b+d*z)/(a+c*z)=(1-s)*p+s*z:=by
  have D:1 ≤ a+c*z:=by linarith only [ap,mul_nonneg cp pos]
  have den:0 < a+c*z:=by linarith
  have Ap:0 < A:=by linarith
  let s:=1/((a+c*z)*A)
  have p3:3 ≤ (a+c*z)*A:=by nlinarith only [mul_nonneg (sub_nonneg.mpr D) Ap.le,large]
  refine ⟨s,⟨by dsimp [s];positivity,(div_le_iff₀ (mul_pos den Ap)).mpr (by linarith)⟩,?_⟩
  have key:A*(d-c*p)=1:=by
    calc A*(d-c*p)=(a+c*p)*d-c*(A*p):=by rw [←ev1];ring
         _=1:=by rw [←ev2];linear_combination det
  dsimp [s]
  field_simp [den.ne',Ap.ne']
  linear_combination (z-p)*key+A*ev2-A*p*ev1
end MinkowskiSeparation.ReturnGap
end

section
-- TiledReturnEigencones
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap Set
open scoped NNReal
structure LoopEigen (w:Word) where
  ray:ℝ
  rate:ℝ
  pos:0<ray
  large:3≤rate
  one:(w.a:ℝ)+w.c*ray=rate
  two:(w.b:ℝ)+w.d*ray=rate*ray
theorem positive_of_trace {w:Word} (det:determinant w=1) (gt:3≤trace w):Floor 1 w:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at det
  change 3≤(w.a:ℤ)+w.d at gt
  have eq:w.a*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=(w.b:ℤ)*w.c+1 by omega)
  have non:0<w.a*w.d:=by omega
  have aa:=Nat.pos_of_mul_pos_right non
  have dd:=Nat.pos_of_mul_pos_left non
  have both:0<w.b*w.c:=by
    by_contra! z
    have one:w.a*w.d=1:=by omega
    have A:=Nat.le_mul_of_pos_right w.a dd
    have D:=Nat.le_mul_of_pos_left w.d aa
    omega
  exact ⟨aa,Nat.pos_of_mul_pos_right both,Nat.pos_of_mul_pos_left both,dd⟩
theorem loop_eigen_exists {w:Word} (det:determinant w=1) (gt:4≤trace w):Nonempty (LoopEigen w):=by
  have floor_:=positive_of_trace det (by omega)
  obtain ⟨p,a,pp,ap,eq,trace_⟩:=positive_eigen w floor_ det
  have pos:(1:ℝ)<a:=by exact_mod_cast ap
  have tr:(a:ℝ)^2+1=((w.a:ℝ)+w.d)*a:=by exact_mod_cast trace_
  have high:(4:ℝ)≤(w.a:ℝ)+w.d:=by change 4≤(w.a:ℤ)+w.d at gt;exact_mod_cast gt
  have grow:(3:ℝ)≤a:=by
    by_contra! less
    have gap:(a:ℝ)^2<3*a:=by nlinarith only [mul_pos (show 0<(a:ℝ) by linarith) (sub_pos.mpr less)]
    nlinarith only [tr,gap,pos,mul_le_mul_of_nonneg_right high (show 0≤(a:ℝ) by linarith)]
  have head:=congrArg Prod.fst eq
  have tail:=congrArg Prod.snd eq
  simp only [applyWord,scaled,mul_one] at head tail
  exact ⟨⟨p,a,by exact_mod_cast pp,grow,by exact_mod_cast head,by exact_mod_cast tail⟩⟩
def projects (w:Word) (before_ after_:ℝ):Prop:=((w.a:ℝ)+w.c*after_)*before_=(w.b:ℝ)+w.d*after_
theorem project_range {w:Word} (floor_:Floor 1 w) {x y:ℝ} (yn:0≤y) (xy:projects w x y):x≤(w.b:ℝ)+w.d:=by
  obtain ⟨a,_,c,_⟩:=floor_
  have aa:(1:ℝ)≤w.a:=by exact_mod_cast a
  have cc:(1:ℝ)≤w.c:=by exact_mod_cast c
  have den:(0:ℝ)<w.a+w.c*y:=by linarith only [aa,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.c) yn]
  have h:(1:ℝ)+y≤w.a+w.c*y:=by linarith only [aa,mul_le_mul_of_nonneg_right cc yn]
  apply (mul_le_mul_iff_right₀ den).mp
  change ((w.a:ℝ)+w.c*y)*x≤_
  rw [xy]
  nlinarith only [mul_le_mul_of_nonneg_right h (show (0:ℝ)≤w.b+w.d by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.b) yn,Nat.cast_nonneg (α:=ℝ) w.d]
theorem project_step {w:Word} (floor_:Floor 1 w) (det:determinant w=1) (e:LoopEigen w)
    {x y:ℝ} (yn:0≤y) (xy:projects w x y):
    ∃s∈Icc (0:ℝ) (1/2),x=(1-s)*e.ray+s*y:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at det
  have de:(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast det
  have aa:(1:ℝ)≤w.a:=by exact_mod_cast floor_.1
  obtain ⟨s,range_,eq⟩:=positive_mobius_step de yn aa (Nat.cast_nonneg w.c) e.large e.one e.two
  have den:(0:ℝ)<w.a+w.c*y:=by linarith only [aa,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.c) yn]
  refine ⟨s,range_,Eq.trans ?_ eq⟩
  exact (eq_div_iff den.ne').mpr (by rw [mul_comm];exact xy)
theorem tiled_future_in_cone {U D:Word} (uF:Floor 1 U) (dF:Floor 1 D)
    (uD:determinant U=1) (dD:determinant D=1) (up:LoopEigen U) (dp:LoopEigen D)
    (z:ℕ→ℝ) (pos:∀i,0≤z i) (step:∀i,projects U (z i) (z (i+1)) ∨ projects D (z i) (z (i+1))):
    ∀i,z i∈Icc (min up.ray dp.ray) (max up.ray dp.ray):=by
  let B:=max ((U.b:ℝ)+U.d) ((D.b:ℝ)+D.d)
  have bounded (i:ℕ):z i≤B:=(step i).elim
    (fun h=>(project_range uF (pos _) h).trans (le_max_left ..))
    (fun h=>(project_range dF (pos _) h).trans (le_max_right ..))
  apply backwards_in_cone (B:=B+up.ray+dp.ray)
  · intro i
    have u:=up.pos;have d:=dp.pos
    have nn:0≤B:= (pos i).trans (bounded i)
    dsimp [distanceOutside]
    apply max_le (by linarith only [nn,u,d])
    apply max_le
    · linarith only [min_le_left up.ray dp.ray,pos i,nn,d.le]
    · linarith only [bounded i,le_max_left up.ray dp.ray,u.le,d.le]
  · intro i
    rcases step i with h|h
    · obtain ⟨s,r,eq⟩:=project_step uF uD up (pos _) h
      rw [eq];exact contracts_to_interval ⟨min_le_left ..,le_max_left ..⟩ r.1 r.2
    · obtain ⟨s,r,eq⟩:=project_step dF dD dp (pos _) h
      rw [eq];exact contracts_to_interval ⟨min_le_right ..,le_max_right ..⟩ r.1 r.2
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FixedReturnEigencones
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion
open Swap Set OMA.S_oeis_a048820
theorem digits_shift (s:ℕ→Bool) (T b d:ℕ):
    digitsMatrix (fun j=>s (T+j)) b d=digitsMatrix s (T+b) d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [digitsMatrix,digitsMatrix,ih,Nat.add_assoc]
theorem actual_projects {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (b d:ℕ):
    projects (digitsMatrix (bit x) b d) (param (cellAt x b) x) (param (cellAt x (b+d)) x):=
  transport_chart hf unit fx nd b d
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReturnPastRows
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open scoped NNReal
noncomputable section
def transposeLoop (w:Word):Word:={w with b:=w.c,c:=w.b}
theorem transpose_floor {n:ℕ} {w:Word} (h:Floor n w):Floor n (transposeLoop w):=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩
theorem transpose_det (w:Word):determinant (transposeLoop w)=determinant w:=by
  dsimp [transposeLoop,determinant];ring
theorem transpose_apply (l:V) (w:Word):applyWord (transposeLoop w) l=rowWord l w:=by
  apply Prod.ext <;> dsimp [applyWord,rowWord,transposeLoop] <;>ring
theorem common_row_context {w:Word} {j:ℕ} (low:Floor (2^j) w) (det:determinant w=1) {e l:V}
    (ep:0<e.1) (lp:0<l.1):cone (distortion j) (rowWord e w) (rowWord l w):=by
  rw [←transpose_apply,←transpose_apply]
  exact common_prefix (transpose_floor low) ((transpose_det w).trans det) lp ep
def rowSlope (l:V):ℝ:=(l.2:ℝ)/(l.1:ℝ)
theorem row_nonneg (l:V):0 ≤ rowSlope l:=by dsimp[rowSlope];positivity
theorem row_head_pos {l:V} {w:Word} (lp:0<l.1) (wp:0<w.a):0<(rowWord l w).1:=
  add_pos_of_pos_of_nonneg (mul_pos lp (by exact_mod_cast wp)) zero_le
theorem row_projects {l:V} (lp:0<l.1) {w:Word} (wp:0<w.a):
    projects (transposeLoop w) (rowSlope (rowWord l w)) (rowSlope l):=by
  have pos:(l.1:ℝ)≠0:=by exact_mod_cast lp.ne'
  have wh:0<((rowWord l w).1:ℝ):=by exact_mod_cast row_head_pos lp wp
  have den:(l.1:ℝ)*w.a+l.2*w.b≠0:=wh.ne'
  dsimp [projects,transposeLoop,rowSlope,rowWord]
  push_cast
  field_simp [pos,den]
theorem project_preserves {w:Word} (fl:Floor 1 w) (dt:determinant w=1) (e:LoopEigen w)
    {x y l h:ℝ} (ep:e.ray∈Icc l h) (yp:y∈Icc l h) (nn:0≤y) (xy:projects w x y):x∈Icc l h:=by
  obtain ⟨s,bounds,eq⟩:=project_step fl dt e nn xy
  have rp:0≤1-s:=by linarith only [bounds.2]
  rw [eq]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left ep.1 rp,mul_le_mul_of_nonneg_left yp.1 bounds.1],
    by nlinarith only [mul_le_mul_of_nonneg_left ep.2 rp,mul_le_mul_of_nonneg_left yp.2 bounds.1]⟩
def loopProduct : List Word→Word
  | []=>Jump.unit
  | w::ws=>w.merge (loopProduct ws)
theorem row_merge (l:V) (A B:Word):rowWord l (A.merge B)=rowWord (rowWord l A) B:=by
  apply Prod.ext <;> dsimp [rowWord,Word.merge] <;> push_cast <;> ring
theorem tiled_row_preserved {U D:Word} (uF:Floor 1 U) (dF:Floor 1 D) (uD:determinant U=1) (dD:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (d:LoopEigen (transposeLoop D))
    (ws:List Word) (tags:∀w∈ws,w=U ∨ w=D) (e:V) (ep:0<e.1)
    (start:rowSlope e∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    rowSlope (rowWord e (loopProduct ws))∈Icc (min u.ray d.ray) (max u.ray d.ray):=by
  induction ws generalizing e with
  | nil=>simpa [loopProduct,rowWord,Jump.unit] using start
  | cons w ws ih=>
    rw [loopProduct,row_merge]
    have more:=ih (fun v h=>tags v (List.mem_cons_of_mem _ h))
    rcases tags w List.mem_cons_self with rfl|rfl
    · exact more _ (row_head_pos ep uF.1) (project_preserves (transpose_floor uF) ((transpose_det _).trans uD) u
        ⟨min_le_left ..,le_max_left ..⟩ start (row_nonneg _) (row_projects ep uF.1))
    · exact more _ (row_head_pos ep dF.1) (project_preserves (transpose_floor dF) ((transpose_det _).trans dD) d
        ⟨min_le_right ..,le_max_right ..⟩ start (row_nonneg _) (row_projects ep dF.1))
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- LoopBilinearBridge
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section
theorem merge_matrix (A B:Word):wordMatrix (A.merge B)=wordMatrix A*wordMatrix B:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [wordMatrix,Word.merge,Matrix.mul_apply,Fin.sum_univ_two]
theorem trace_matrix (w:Word):(wordMatrix w).trace=(Christoffel.trace w:ℝ):=by
  simp [wordMatrix,Matrix.trace,Fin.sum_univ_two,Christoffel.trace]
theorem eigen_trace {w:Word} (dt:determinant w=1) (e:LoopEigen w):
    (wordMatrix w).trace=e.rate+1/e.rate:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at dt
  have de:(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast dt
  have char_:e.rate^2+1=((w.a:ℝ)+w.d)*e.rate:=by linear_combination ((w.d:ℝ)-e.rate)*e.one-(w.c:ℝ)*e.two-de
  have ne:e.rate≠0:=by have:=e.large;linarith
  rw [trace_matrix]
  change (((w.a:ℤ)+w.d:ℤ):ℝ)=_
  push_cast
  field_simp [ne]
  nlinarith only [char_]
theorem same_eigen_rate {w:Word} (e:LoopEigen w) (l:LoopEigen (transposeLoop w)):
    e.rate=l.rate:=by
  have c:(w.a:ℝ)+w.b*l.ray=l.rate:=l.one
  have d:(w.c:ℝ)+w.d*l.ray=l.rate*l.ray:=l.two
  have pos:0<1+l.ray*e.ray:=by have:=mul_pos l.pos e.pos;linarith
  apply mul_right_cancel₀ pos.ne' (b:=1+l.ray*e.ray)
  linear_combination -e.one-l.ray*e.two+c+e.ray*d
theorem right_eigen_vec {w:Word} (e:LoopEigen w):
    wordMatrix w *ᵥ futureCol e.ray=e.rate • futureCol e.ray:=by
  ext i;fin_cases i
  · simpa [wordMatrix,futureCol,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using e.one
  · simpa [wordMatrix,futureCol,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using e.two
theorem left_eigen_vec {w:Word} (e:LoopEigen w) (l:LoopEigen (transposeLoop w)):
    futureCol l.ray ᵥ* wordMatrix w=e.rate • futureCol l.ray:=by
  rw [same_eigen_rate e l]
  ext i;fin_cases i
  · simpa [wordMatrix,futureCol,Matrix.vecMul,dotProduct,Fin.sum_univ_two,transposeLoop,mul_comm] using l.one
  · simpa [wordMatrix,futureCol,Matrix.vecMul,dotProduct,Fin.sum_univ_two,transposeLoop,mul_comm] using l.two
theorem ordered_blend {a z b:ℝ} (az:a≤z) (zb:z≤b):
    ∃p q:ℝ,0≤p ∧ 0≤q ∧ futureCol z=MinkowskiSeparation.ReturnGap.blend (futureCol a) (futureCol b) p q:=by
  by_cases eq:a=b
  · have za:z=a:=by linarith
    exact ⟨1,0,zero_le_one,le_rfl,by simp [za,MinkowskiSeparation.ReturnGap.blend]⟩
  have den:0<b-a:=sub_pos.mpr (lt_of_le_of_ne (az.trans zb) eq)
  refine ⟨(b-z)/(b-a),(z-a)/(b-a),div_nonneg (sub_nonneg.mpr zb) den.le,div_nonneg (sub_nonneg.mpr az) den.le,?_⟩
  ext i;fin_cases i <;> simp [futureCol,MinkowskiSeparation.ReturnGap.blend] <;>field_simp [den.ne'] <;>ring
theorem interval_blend {z a b:ℝ} (inside:z∈Icc (min a b) (max a b)):
    ∃p q:ℝ,0≤p ∧ 0≤q ∧ futureCol z=MinkowskiSeparation.ReturnGap.blend (futureCol a) (futureCol b) p q:=by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h] at inside
    exact ordered_blend inside.1 inside.2
  · rw [min_eq_right h,max_eq_left h] at inside
    obtain ⟨u,v,up,vp,eq⟩:=ordered_blend inside.1 inside.2
    exact ⟨v,u,vp,up,eq.trans (by unfold MinkowskiSeparation.ReturnGap.blend;rw [add_comm])⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- BalancedWindowFloor
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion
theorem constant_profile {s:ℕ→Bool} {z d:ℕ} {v:Bool} (same:∀i<d,s (z+i)=v):
    subcounts (zeroPrefix s) z d=if v then 0 else (d:ℤ):=by
  induction d with
  | zero=>simp [subcounts]
  | succ d ih=>
    have diff:=zero_delta s z d
    rw [same d (by omega),ih (fun i hi=>same i (by omega))] at diff
    cases v <;> simp_all only [Bool.false_eq_true,if_false,if_true,Nat.cast_succ] <;> omega
theorem balanced_six_mixed {s:ℕ→Bool} {α:ℝ} {L:ℕ} (small:6<L)
    (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix s) L) (z:ℕ):
    ∀v:Bool,∃i:Fin 6,s (z+i.val)=v:=by
  intro v
  have cnt:=legal z 6 (by decide) small
  norm_num only [Nat.cast_ofNat] at cnt
  have low:(1:ℤ)≤⌊6*α⌋:=Int.le_floor.mpr (by simpa using lo)
  have high:⌈6*α⌉≤(5:ℤ):=Int.ceil_le.mpr (by simpa using hi)
  by_contra! missing
  have same:∀i<6,s (z+i)=!v:=by
    intro i fit
    have h:=missing (⟨i,fit⟩:Fin 6)
    cases v <;> cases q:s (z+i) <;>simp_all
  have eq:=constant_profile same
  cases v <;> simp at eq <;>omega
theorem six_floor {s:ℕ→Bool} (z:ℕ) (mixed:∀v:Bool,∃i:Fin 6,s (z+i.val)=v):
    Floor 1 (digitsMatrix s z 6):=by
  let w:=List.ofFn (fun i:Fin 6=>s (z+i.val))
  have read_:reads s z w:=by intro i fit;simp only [w,List.getElem_ofFn]
  have mat:digitsMatrix s z 6=matrixWord w:=by simpa [w] using reads_matrix read_
  have eq:w=[s z,s (z+1),s (z+2),s (z+3),s (z+4),s (z+5)]:=by
    simp [w,List.ofFn_succ]
  have member (v:Bool):v∈w:=by obtain ⟨i,e⟩:=mixed v;exact List.mem_ofFn.mpr ⟨i,e⟩
  rw [mat,eq]
  exact mixed_six _ _ _ _ _ _ (eq ▸ member true) (eq ▸ member false)
theorem floor_long_tail {s:ℕ→Bool} (six:∀z,Floor 1 (digitsMatrix s z 6)) (z d j:ℕ)
    (len:6*(j+1)≤d):Floor (2^j) (digitsMatrix s z d):=by
  have packed (j:ℕ):Floor (2^j) (digitsMatrix s z (6*(j+1))):=by
    induction j with
    | zero=>simpa using six z
    | succ j ih=>
      rw [show 6*(j+1+1)=6*(j+1)+6 by omega,digits_join]
      have mul:=floor_merge ih (six (z+6*(j+1)))
      simpa [pow_succ,Nat.mul_comm] using mul
  let q:=6*(j+1)
  have pd:=packed j
  have eq:q+(d-q)=d:=Nat.add_sub_of_le len
  have de:=digit_diagonals s (z+q) (d-q)
  let A:=digitsMatrix s z q
  let B:=digitsMatrix s (z+q) (d-q)
  change Floor (2^j) A at pd
  have diag:0<B.a ∧ 0<B.d:=⟨de.1,de.2.1⟩
  rw [←eq,digits_join]
  change Floor (2^j) (A.merge B)
  obtain ⟨a,b,c,e⟩:=pd
  refine ⟨a.trans ((Nat.le_mul_of_pos_right _ diag.1).trans (Nat.le_add_right _ _)),
    b.trans ((Nat.le_mul_of_pos_right _ diag.1).trans (Nat.le_add_right _ _)),
    c.trans ((Nat.le_mul_of_pos_right _ diag.2).trans (Nat.le_add_left _ _)),
    e.trans ((Nat.le_mul_of_pos_right _ diag.2).trans (Nat.le_add_left _ _))⟩
theorem balanced_context_floor {s:ℕ→Bool} {α:ℝ} {L:ℕ} (small:6<L)
    (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix s) L) (z d j:ℕ)
    (size:6*(j+1)≤d):Floor (2^j) (digitsMatrix s z d):=
  floor_long_tail (fun t=>six_floor t (balanced_six_mixed small lo hi legal t)) z d j size
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FiniteTiledPast
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion
open MinkowskiLocalSlopes.Mesh Swap Set
open scoped NNReal
noncomputable section
theorem common_fixed_past {x:ℝ} (xp:0≤x) (T b d j:ℕ) {α:ℝ} {L:ℕ}
    (small:6<L) (lo:1≤6*α) (hi:6*α≤5)
    (legal:shortCounts α (zeroPrefix (fun t=>bit x (T+t))) L) (size:6*(j+1)≤d)
    {U D:Word} (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (v:LoopEigen (transposeLoop D))
    (ws:List Word) (tags:∀w∈ws,w=U ∨ w=D)
    (tile:digitsMatrix (bit x) (T+b) d=loopProduct ws):
    let l:=boxRow (cellAt x (T+b+d))
    ∃e:V,0<e.1 ∧ rowSlope e∈Icc (min u.ray v.ray) (max u.ray v.ray) ∧ cone (distortion j) e l:=by
  intro l
  let initial:V:=(1,u.ray.toNNReal)
  have ip:0 < initial.1:=zero_lt_one
  have start:rowSlope initial=u.ray:=by simp [rowSlope,initial,Real.coe_toNNReal _ u.pos.le]
  let W:=digitsMatrix (bit x) (T+b) d
  have fl:Floor (2^j) W:=by
    have f:=balanced_context_floor small lo hi legal b d j size
    rwa [digits_shift] at f
  have det:determinant W=1:=(digit_diagonals (bit x) (T+b) d).2.2
  have ap:0<W.a:=(Nat.two_pow_pos j).trans_le fl.1
  let r:=boxRow (cellAt x (T+b))
  have rp:0<r.1:=by change 0<((cellAt x (T+b)).b:ℝ≥0);exact_mod_cast positive (T+b) (address x (T+b))
  have act:rowWord r W=l:=by
    dsimp only [l,r]
    rw [←boxrow_act]
    exact congrArg boxRow (matrix_fits xp (T+b) d)
  refine ⟨rowWord initial W,row_head_pos ip ap,?_,?_⟩
  · change rowSlope (rowWord initial (digitsMatrix (bit x) (T+b) d))∈_
    rw [tile]
    exact tiled_row_preserved uf df ud dd u v ws tags initial ip (start ▸ ⟨min_le_left ..,le_max_left ..⟩)
  · rw [←act]
    exact common_row_context fl det ip rp
theorem product_between_boundaries {s:ℕ→Bool} {A:ℕ→ℕ} (inc:StrictMono A)
    {U D:Word} (step:∀i,digitsMatrix s (A i) (A (i+1)-A i)=U ∨ digitsMatrix s (A i) (A (i+1)-A i)=D)
    (i n:ℕ):∃ws:List Word,(∀w∈ws,w=U ∨ w=D) ∧ digitsMatrix s (A i) (A (i+n)-A i)=loopProduct ws:=by
  induction n generalizing i with
  | zero=>exact ⟨[],by simp,by simp [digitsMatrix,loopProduct]⟩
  | succ n ih=>
    obtain ⟨ws,tags,tail⟩:=ih (i+1)
    let q:=A (i+1)-A i
    let w:=digitsMatrix s (A i) q
    refine ⟨w::ws,fun v mem=>?_,?_⟩
    · rcases List.mem_cons.mp mem with rfl|h
      · exact step i
      · exact tags _ h
    · have hi:=inc (Nat.lt_succ_self i)
      have stop:=inc.monotone (show i+1 ≤ i+1+n by omega)
      have first:A i+q=A (i+1):=Nat.add_sub_of_le hi.le
      have shift:i+(n+1)=i+1+n:=by omega
      rw [shift,show A (i+1+n)-A i=q+(A (i+1+n)-A (i+1)) by dsimp[q];omega,digits_join,first,tail]
      rfl
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReferenceLoopGain
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section
structure JointTrace (U D:Word) (t L:ℕ):Prop where
  mixed:trace (U.merge D)=t
  fricke:FrickeFive (trace U) (trace D) t
  growing:max (trace U) (trace D)≤t
  long:6≤L
  parity:t%2=1-L%2
theorem JointTrace.swap {U D:Word} {t L:ℕ} (h:JointTrace U D t L):JointTrace D U t L:=by
  refine ⟨(trace_conjugate _ _).trans h.mixed,?_,by simpa only [max_comm (trace D) (trace U)] using h.growing,h.long,h.parity⟩
  have hf:=h.fricke
  unfold FrickeFive at hf ⊢
  linear_combination hf
theorem columns_pos {a b:ℝ} (p:0≤a) (q:0≤b):0<futureCol a ⬝ᵥ futureCol b:=by
  simp [futureCol,dotProduct,Fin.sum_univ_two]
  linarith only [mul_nonneg p q]
theorem reference_loop_sign {U D:Word} {t L:ℕ} (h:JointTrace U D t L)
    (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen U) (d:LoopEigen D) (v:LoopEigen (transposeLoop U)) (w:LoopEigen (transposeLoop D))
    {σ z:ℝ} (past:σ∈Icc (min v.ray w.ray) (max v.ray w.ray)) (future:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    let g:=eval (wordMatrix (U.merge D)) (futureCol σ) (futureCol z)/(futureCol σ ⬝ᵥ futureCol z)
    (t^2<2^L ∧ g^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<g^2):=by
  intro g
  obtain ⟨a,b,ap,bp,pe⟩:=interval_blend past
  obtain ⟨c,e,cp,ep,fe⟩:=interval_blend future
  have sp:0≤σ:=(le_min v.pos.le w.pos.le).trans past.1
  have zp:0≤z:=(le_min u.pos.le d.pos.le).trans future.1
  have pos:=columns_pos sp zp
  rw [pe,fe] at pos
  have uu:=eigen_trace ud u
  have dd':=eigen_trace dd d
  have both:(wordMatrix U*wordMatrix D).trace=(t:ℝ):=by rw [←merge_matrix,trace_matrix,h.mixed];simp
  have gf:=h.fricke
  unfold FrickeFive at gf
  have fr:(wordMatrix U).trace^2+(wordMatrix D).trace^2+(wordMatrix U*wordMatrix D).trace^2-
      (wordMatrix U).trace*(wordMatrix D).trace*(wordMatrix U*wordMatrix D).trace=5:=by
    rw [both,trace_matrix,trace_matrix];exact_mod_cast gf
  obtain ⟨up,dp⟩:=max_le_iff.mp h.growing
  have ub:(wordMatrix U).trace≤(t:ℝ):=by rw [trace_matrix];exact_mod_cast up
  have db:(wordMatrix D).trace≤(t:ℝ):=by rw [trace_matrix];exact_mod_cast dp
  rw [uu] at ub
  rw [dd'] at db
  have ul:0<u.rate:=by have:=u.large;linarith
  have dl:0<d.rate:=by have:=d.large;linarith
  have large:max u.rate d.rate≤(t:ℝ):=max_le (by linarith [one_div_pos.mpr ul]) (by linarith [one_div_pos.mpr dl])
  have interval:=rate_in_cone (left_eigen_vec u v) (right_eigen_vec u) (left_eigen_vec d w) (right_eigen_vec d)
    uu dd' u.large d.large fr (both ▸ large) (columns_pos v.pos.le u.pos.le).le (columns_pos v.pos.le d.pos.le).le
    (columns_pos w.pos.le u.pos.le).le (columns_pos w.pos.le d.pos.le).le ap bp cp ep pos
  rw [←pe,←fe,both,←merge_matrix] at interval
  rw [uu,dd',both] at fr
  exact buffered_direction u.large d.large large h.long h.parity fr interval
theorem real_return_gain {e:V} (head:0<e.1) (w:Word) {z:ℝ} (zp:0≤z):
    ((returnGain e (1,z.toNNReal) w:ℝ≥0):ℝ)=
    eval (wordMatrix w) (futureCol (rowSlope e)) (futureCol z)/(futureCol (rowSlope e) ⬝ᵥ futureCol z):=by
  have hp:0<(e.1:ℝ):=by exact_mod_cast head
  have h2:0≤(e.2:ℝ):=NNReal.coe_nonneg _
  have nd:0<(e.1:ℝ)+(e.2:ℝ)*z:=by linarith only [hp,mul_nonneg h2 zp]
  have rd:0<1+(e.2:ℝ)/(e.1:ℝ)*z:=by have:=mul_nonneg (div_nonneg h2 hp.le) zp;linarith
  simp [returnGain,MinkowskiSeparation.Swaps.Distortion.pair,applyWord,eval,wordMatrix,futureCol,dotProduct,Matrix.mulVec,Fin.sum_univ_two,rowSlope,Real.coe_toNNReal _ zp]
  field_simp [nd.ne',rd.ne',hp.ne']
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- DistortedLoopSecants
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section
theorem box_return_gain (s:Box) (w:Word) {z:ℝ} (zp:0≤z):
    ((returnGain (boxRow s) (1,z.toNNReal) w:ℝ≥0):ℝ)=weight (w.act s) z/weight s z:=by
  simp [returnGain,MinkowskiSeparation.Swaps.Distortion.pair,boxRow,weight,Jump.Word.act,applyWord,Real.coe_toNNReal _ zp]
  ring
theorem distorted_loop_secant {U D:Word} {t L j:ℕ} (h:JointTrace U D t L)
    (size:L+2≤j) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen U) (d:LoopEigen D) (v:LoopEigen (transposeLoop U)) (w:LoopEigen (transposeLoop D))
    {e:V} (head:0<e.1) (past:rowSlope e∈Icc (min v.ray w.ray) (max v.ray w.ray))
    {s:Box} (sb:0<s.b) (co:cone (distortion j) e (boxRow s))
    {z:ℝ} (future:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    let g:=weight ((U.merge D).act s) z/weight s z
    (t^2<2^L ∧ g^2<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L<g^2):=by
  intro g
  let Vz:V:=(1,z.toNNReal)
  let M:=U.merge D
  have zp:0≤z:=(le_min u.pos.le d.pos.le).trans future.1
  have ep:0<MinkowskiSeparation.Swaps.Distortion.pair e Vz:=by
    simpa [MinkowskiSeparation.Swaps.Distortion.pair,Vz] using add_pos_of_pos_of_nonneg head (show 0≤e.2*z.toNNReal from zero_le)
  have sp:0<MinkowskiSeparation.Swaps.Distortion.pair (boxRow s) Vz:=by
    have bpos:0<(s.b:ℝ≥0):=by exact_mod_cast sb
    simpa [MinkowskiSeparation.Swaps.Distortion.pair,Vz,boxRow] using add_pos_of_pos_of_nonneg bpos (show 0≤(s.d:ℝ≥0)*z.toNNReal from zero_le)
  let G:ℝ:=returnGain e Vz M
  have ref:=reference_loop_sign h ud dd u d v w past future
  have match_:G=eval (wordMatrix M) (futureCol (rowSlope e)) (futureCol z)/(futureCol (rowSlope e) ⬝ᵥ futureCol z):=real_return_gain head _ zp
  change (t^2<2^L ∧ _^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<_^2) at ref
  rw [←match_] at ref
  have real_:((returnGain (boxRow s) Vz M:ℝ≥0):ℝ)=g:=box_return_gain s M zp
  have eq:((distortion j:ℝ≥0):ℝ)=1+1/(4:ℝ)^j:=by simp [distortion]
  obtain ⟨up,down⟩:=cone_return_gain co M ep sp
  have up' := NNReal.coe_le_coe.mpr up
  have down' := NNReal.coe_le_coe.mpr down
  rw [NNReal.coe_mul,eq,real_] at up' down'
  have ht:=distorted_gain_sign (NNReal.coe_nonneg (returnGain e Vz M)) (real_ ▸ NNReal.coe_nonneg _) L j size up' down'
  exact ref.imp (fun r=>⟨r.1,ht.1 r.2⟩) (fun r=>⟨r.1,ht.2 r.2⟩)
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ReturnVisitTiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section
structure ReturnTiles (s:ℕ→Bool) (A:ℕ→ℕ) (upper:ℕ→Bool) (m n:ℕ) (U D:Word):Prop where
  step:∀i,A (i+1)=A i+(if upper i then m else n)
  tile:∀i,digitsMatrix s (A i) (if upper i then m else n)=(if upper i then U else D)
theorem schedule_tiles {s:ℕ→Bool} {H:ℕ→ℤ} {k:ℤ} {m n b:ℕ} (mp:0 < m) (np:0 < n)
    (read_:∀r t:ℕ,t < m+n → profile k (m+n:ℕ) (H r) t=subcounts (zeroPrefix s) r t)
    (hits:∀i,central k (H (visits H k m n b i))):
    let A:=visits H k m n b
    ReturnTiles s A (fun i=>decide (H (A i)=k)) m n
      (matrixWord (profileWord k (m+n) k m)) (matrixWord (profileWord k (m+n) (k-1) n)):=by
  intro A
  refine ⟨fun i=>by simp [A,visits],?_⟩
  intro i
  by_cases eq:H (A i)=k
  · simp only [decide_eq_true_eq,if_pos eq]
    apply actual_profile_matrix
    intro t ht;simpa only [eq] using (read_ (A i) t (by omega)).symm
  · have d: H (A i)=k-1:=(hits i).resolve_right eq
    simp only [decide_eq_true_eq,if_neg eq]
    apply actual_profile_matrix
    intro t ht;simpa only [d] using (read_ (A i) t (by omega)).symm
theorem ReturnTiles.one {s:ℕ→Bool} {A:ℕ→ℕ} {upper:ℕ→Bool} {m n:ℕ} {U D:Word}
    (h:ReturnTiles s A upper m n U D) (i:ℕ):
    digitsMatrix s (A i) (A (i+1)-A i)=U ∨ digitsMatrix s (A i) (A (i+1)-A i)=D:=by
  rw [h.step,Nat.add_sub_cancel_left,h.tile]
  split <;>simp
theorem ReturnTiles.mixed {s:ℕ→Bool} {A:ℕ→ℕ} {upper:ℕ→Bool} {m n:ℕ} {U D:Word}
    (h:ReturnTiles s A upper m n U D) (i:ℕ) (mix:upper i≠upper (i+1)):
    A (i+2)=A i+(m+n) ∧ digitsMatrix s (A i) (m+n)=(if upper i then U.merge D else D.merge U):=by
  have one:=h.step i
  have two:=h.step (i+1)
  change A (i+2)=_ at two
  have a:=h.tile i
  have b:=h.tile (i+1)
  cases x:upper i <;> cases y:upper (i+1) <;> simp [x,y] at mix one two a b ⊢
  · refine ⟨by omega,?_⟩
    rw [Nat.add_comm m n,digits_join,←one,a,b]
  · refine ⟨by omega,?_⟩
    rw [digits_join,←one,a,b]
theorem visit_future {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) {T m n:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word}
    (tiles:ReturnTiles (fun t=>bit x (T+t)) A upper m n U D) (inc:StrictMono A)
    (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1) (u:LoopEigen U) (d:LoopEigen D):
    ∀i,param (cellAt x (T+A i)) x∈Icc (min u.ray d.ray) (max u.ray d.ray):=by
  let z:=fun i=>param (cellAt x (T+A i)) x
  apply tiled_future_in_cone uf df ud dd u d z (fun i=>(tail_positive hf unit fx nd _).le)
  intro i
  have h:=actual_projects hf unit fx nd (T+A i) (A (i+1)-A i)
  rw [Nat.add_assoc,Nat.add_sub_of_le (inc.monotone i.le_succ)] at h
  have opts:=tiles.one i
  simp only [digits_shift] at opts
  rcases opts with eq|eq
  · exact Or.inl (eq ▸ h)
  · exact Or.inr (eq ▸ h)
theorem visit_past {x:ℝ} (xp:0≤x) {T m n j:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word}
    (tiles:ReturnTiles (fun t=>bit x (T+t)) A upper m n U D) (inc:StrictMono A)
    (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (d:LoopEigen (transposeLoop D)) {α:ℝ}
    (small:6 < m+n) (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix (fun t=>bit x (T+t))) (m+n))
    (i:ℕ) (late:A 0+6*(j+1)≤A i):
    ∃e:V,0<e.1 ∧ rowSlope e∈Icc (min u.ray d.ray) (max u.ray d.ray) ∧ cone (distortion j) e (boxRow (cellAt x (T+A i))):=by
  obtain ⟨ws,tags,product⟩:=product_between_boundaries inc tiles.one 0 i
  simp only [Nat.zero_add,digits_shift] at product
  have h:=common_fixed_past xp T (A 0) (A i-A 0) j small lo hi legal (by omega) uf df ud dd u d ws tags product
  rwa [Nat.add_assoc,Nat.add_sub_of_le (show A 0 ≤ A i by omega)] at h
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FixedMixedVisitOrder
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section
theorem fixed_mixed_visit_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃N:ℕ,∀{T m n τ:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word} {α:ℝ},
    ReturnTiles (fun j=>bit x (T+j)) A upper m n U D → StrictMono A →
    6  <  m+n → 1 ≤ 6*α → 6*α ≤ 5 → shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (m+n) →
    JointTrace U D τ (m+n) → determinant U=1 → determinant D=1 → 4 ≤ trace U → 4 ≤ trace D →
    ∀i,T+A i ≥ N → A 0+6*(m+n+3) ≤ A i → upper i ≠ upper (i+1) →
    if τ^2 < 2^(m+n) then suffixValue x (T+A (i+2)) ≤ suffixValue x (T+A i)
    else suffixValue x (T+A i) ≤ suffixValue x (T+A (i+2)):=by
  obtain ⟨N,order⟩:=eventual_return_order hf unit fx nd peak
  refine ⟨N,?_⟩
  intro T m n τ A upper U D α tiles inc long lo hi legal joint ud dd u4 d4 i late size mix
  obtain ⟨u⟩:=loop_eigen_exists ud u4
  obtain ⟨d⟩:=loop_eigen_exists dd d4
  have ut:trace (transposeLoop U)=trace U:=rfl
  have dt:trace (transposeLoop D)=trace D:=rfl
  obtain ⟨v⟩:=loop_eigen_exists ((transpose_det _).trans ud) (ut ▸ u4)
  obtain ⟨w⟩:=loop_eigen_exists ((transpose_det _).trans dd) (dt ▸ d4)
  have uf:=positive_of_trace ud (show 3 ≤ trace U by omega)
  have df:=positive_of_trace dd (show 3 ≤ trace D by omega)
  let L:=m+n
  let s:=cellAt x (T+A i)
  let t:=cellAt x (T+A (i+2))
  obtain ⟨time,mat⟩:=tiles.mixed i mix
  rw [digits_shift] at mat
  have clock:T+A (i+2)=T+A i+L:=by dsimp[L];omega
  have fit:((if upper i then U.merge D else D.merge U).act s)=t:=by
    dsimp [s,t];rw [←mat,clock];exact matrix_fits unit.1 _ _
  have all_:=visit_future hf unit fx nd tiles inc uf df ud dd u d
  obtain ⟨e,head,past,co⟩:=visit_past unit.1 tiles inc uf df ud dd v w long lo hi legal i size
  have sb:0 < s.b:=positive _ _
  let gain:=fun z=>weight t z/weight s z
  have sign (z:ℝ) (fz:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
      (τ^2 < 2^L ∧ (gain z)^2 < (2:ℝ)^L) ∨ (2^L+9 ≤ τ^2 ∧ (2:ℝ)^L < (gain z)^2):=by
    cases tag:upper i with
    | false=>
      simp [tag] at fit
      have p:rowSlope e∈Icc (min w.ray v.ray) (max w.ray v.ray):=by simpa only [min_comm w.ray,max_comm w.ray] using past
      have z':z∈Icc (min d.ray u.ray) (max d.ray u.ray):=by simpa only [min_comm d.ray,max_comm d.ray] using fz
      have h:=distorted_loop_secant joint.swap (le_refl (L+2)) dd ud d u w v head p sb co z'
      dsimp only at h;rw [fit] at h;exact h
    | true=>
      simp [tag] at fit
      have h:=distorted_loop_secant joint (le_refl (L+2)) ud dd u d v w head past sb co fz
      dsimp only at h;rw [fit] at h;exact h
  have start:=sign _ (all_ i)
  have finish:=sign _ (all_ (i+2))
  have o:=order (T+A i) late L
  rw [←clock] at o
  change ((2:ℝ)^L < (gain (param s x))^2 → (2:ℝ)^L < (gain (param t x))^2 → _) ∧
    ((gain (param s x))^2 < (2:ℝ)^L → (gain (param t x))^2 < (2:ℝ)^L → _) at o
  split
  · next below=>
      change τ^2 < 2^L at below
      exact o.2 (start.resolve_right (fun h=>by omega)).2 (finish.resolve_right (fun h=>by omega)).2
  · next above=>
      change ¬τ^2 < 2^L at above
      exact o.1 (start.resolve_left (fun h=>above h.1)).2 (finish.resolve_left (fun h=>above h.1)).2
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ContactSixDigits
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
theorem six_window {s:ℕ→Bool} (spacing:zeroSpacing s 4 6) (rec_:recurrentDigits s):
    ∃ T:ℕ,∀ m≥T,Mixed s m (m+6):=by
  obtain ⟨T,gaps⟩:=spacing
  obtain ⟨Z,zt,first⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z ≤ i ∧ i ≤ j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,first,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  refine ⟨Z,?_⟩
  intro m late v
  cases v
  · obtain ⟨i,_,ia,iz,close⟩:=covered (m+5) (by omega)
    exact ⟨i,by omega,by omega,iz⟩
  · cases eq:s m
    · obtain ⟨d,dl,_,_,ones⟩:=gaps m (by omega) eq
      exact ⟨m+1,by omega,by omega,ones 1 (by decide) (by omega)⟩
    · exact ⟨m,le_rfl,by omega,eq⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- InteriorPeakData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
structure InteriorPeak (f:ℝ→ℝ) (x:ℝ):Prop where
  dom:x∈Ioo (0:ℝ) 1
  fixed:f x=x
  nd:Nondyadic x
  peak:IsLocalMax (fun t=>f t-t) x
theorem InteriorPeak.unit {f:ℝ→ℝ} {x:ℝ} (h:InteriorPeak f x):x∈Ico (0:ℝ) 1:=⟨h.dom.1.le,h.dom.2⟩
theorem lower_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun t=>f t-t) x):InteriorPeak f x:=
  ⟨⟨half.1,by linarith [half.2]⟩,fx,fun n j=>Orbit.no_left_dyadic hf half fx n j,peak⟩
theorem InteriorPeak.six {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):
    ∃T:ℕ,∀m≥T,Mixed (bit x) m (m+6):=by
  have rec_:=nondyadic_recurrent h.dom.1.le h.nd
  exact six_window (oriented_spacing (max_forbidden hf h.unit h.fixed h.nd h.peak) rec_) rec_
theorem InteriorPeak.bad {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):BadlyApproximable x:=by
  have rec_:=nondyadic_recurrent h.dom.1.le h.nd
  obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing (max_forbidden hf h.unit h.fixed h.nd h.peak) rec_) rec_
  exact graph_bad_of_mix hf h.dom (by rw [h.fixed];exact h.unit) (by rw [h.fixed];exact h.nd) (by simpa only [h.fixed] using mix)
theorem InteriorPeak.return_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) (α:ℝ) (v:FareyBracket α),Irrational α →
      shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
      ∃H:ℕ→ℤ,Walk (v.a+v.b) (v.m+v.n:ℕ) H ∧
      (∀b t:ℕ,t < v.m+v.n → profile (v.a+v.b) (v.m+v.n:ℕ) (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t) ∧
      ∀b q N:ℕ,0 < q → q < v.m+v.n → (∀i≤N,H (b+i*q)=H b) → (N+1)*q < T+b+2*q+C:=by
  obtain ⟨C,lim⟩:=shifted_return_cutoff h.unit.1 (h.bad hf)
  refine ⟨C,fun T α v irr legal=>?_⟩
  obtain ⟨H,walk,read_⟩:=legal_walk v irr legal
  exact ⟨H,walk,read_,lim T H _ _ read_⟩
theorem reflected_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):InteriorPeak f (1-x):=by
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have seed:=OMA.half_localization f hf x half fx
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [seed.1],by linarith [half.2]⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  exact ⟨⟨by linarith [half.2],by linarith [half.1]⟩,by rw [hf.2.2.2.1 x unit,fx],
    nondyadic_reflect half.1.le nd,reflected_maximum hf wide fx valley⟩
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- DirectedReturnIsolation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section
theorem cross_visit {A:ℕ→ℕ} (inc:StrictMono A) {L:ℕ} (step:∀i,A (i+1)  <  A i+L) (K:ℕ) (start:A 0 ≤ K) (pos:0  <  L):
    ∃r,K ≤ A r ∧ A r < K+L:=by
  have grows (i:ℕ):i ≤ A i:=by
    induction i with
    | zero=>omega
    | succ i ih=>exact Nat.succ_le_of_lt (ih.trans_lt (inc (Nat.lt_succ_self i)))
  have reaches:∃i,K ≤ A i:=⟨K,grows K⟩
  let r:=Nat.find reaches
  have hit:K ≤ A r:=Nat.find_spec reaches
  refine ⟨r,hit,?_⟩
  cases eq:r with
  | zero=>omega
  | succ j=>
    have a:j < r:=by omega
    have before:=Nat.find_min reaches a
    have after_:=step j
    omega
theorem directed_return_isolation_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α) (τ:ℕ),Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b
    let X:=trace (matrixWord (word v.a v.m));let Y:=trace (matrixWord (word v.b v.n))
    0  <  k → k  <  (L:ℤ) → 2 ≤ v.m → 6  <  L → 1 ≤ 6*α → 6*α ≤ 5 →
    4 ≤ X → 4 ≤ Y → trace (matrixWord (word k L))=τ → FrickeFive X Y τ → max X Y ≤ τ → τ%2=1-L%2 →
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
  obtain ⟨N,orders⟩:=fixed_mixed_visit_order hf c.unit c.fixed c.nd c.peak
  obtain ⟨C,limits⟩:=c.return_cutoff hf
  refine ⟨2*N+C+36,?_⟩
  intro T α v τ irr legal L k X Y kp kl mh long lo hi x4 y4 trace_ fr grows parity
  obtain ⟨H,walk,read_,budget⟩:=limits T α v irr legal
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  obtain ⟨b,bl,entry⟩:=first_visit kp kl det walk 0
  simp only [Nat.zero_add] at entry
  have fit:b < L:=by exact_mod_cast bl
  let A:=visits H k v.m v.n b
  obtain ⟨hits,inc,between⟩:=visit_schedule kp kl v.mp v.np len det walk b entry
  let upper:=fun i=>decide (H (A i)=k)
  let U:=matrixWord (profileWord k L k v.m)
  let D:=matrixWord (profileWord k L (k-1) v.n)
  have tiles:ReturnTiles (fun t=>bit x (T+t)) A upper v.m v.n U D:=schedule_tiles v.mp v.np read_ hits
  obtain ⟨uTrace,dTrace,mixTrace,_⟩:=loop_trace_identities v kp kl mh
  have uX:trace U=X:=uTrace
  have dY:trace D=Y:=dTrace
  have joint:JointTrace U D τ L:=⟨mixTrace.trans trace_,uX ▸ dY ▸ fr,uX ▸ dY ▸ grows,by omega,parity⟩
  have up4:4 ≤ trace U:=uX ▸ x4
  have dn4:4 ≤ trace D:=dY ▸ y4
  have mx:0 < v.m:=v.mp
  have nx:0 < v.n:=v.np
  have small (i:ℕ):A (i+1) < A i+L:=by rw [tiles.step];dsimp [L];split <;>omega
  have a0:A 0=b:=rfl
  obtain ⟨r,late,soon⟩:=cross_visit (A:=A) inc small (N+b+6*(L+3)) (by omega) (by omega)
  change N+b+6*(L+3) ≤ A r at late
  change A r < N+b+6*(L+3)+L at soon
  let E:=fun i=>A (r+i)
  let tag:=if τ^2 < 2^L then k-1 else k
  let q:=if τ^2 < 2^L then v.n else v.m
  have qp:0 < q:=by dsimp[q];split <;>omega
  have ql:q < L:=by dsimp[q,L];split <;>omega
  have step (i:ℕ) (tagged:H (E i)=tag):E (i+1)=E i+q:=by
    change A ((r+i)+1)=A (r+i)+q
    rw [tiles.step];change H (A (r+i))=tag at tagged
    by_cases cut:τ^2 < 2^L
    · simp [q,tag,cut] at tagged ⊢
      simp [upper,show H (A (r+i)) ≠ k by omega]
    · simp [q,tag,cut] at tagged ⊢
      simp [upper,tagged]
  have forbid (i:ℕ) (old:H (E i) ≠ tag) (new_:H (E (i+1))=tag):H (E (i+2)) ≠ tag:=by
    intro after_
    let j:=r+i
    have lj:A r ≤ A j:=inc.monotone (by dsimp[j];omega)
    have opp:upper j ≠ upper (j+1):=by
      have opts:=hits j
      change H (A j)=k-1 ∨ H (A j)=k at opts
      change H (A j) ≠ tag at old
      change H (A (j+1))=tag at new_
      by_cases cut:τ^2 < 2^L
      · simp [tag,cut] at old new_
        simp [upper,opts.resolve_left old,show H (A (j+1)) ≠ k by omega]
      · simp [tag,cut] at old new_
        simp [upper,old,new_]
    have ord:=orders (A:=A) tiles inc long lo hi legal joint (determinant_one _) (determinant_one _) up4 dn4 j (by omega) (by omega) opp
    change H (A j) ≠ tag at old
    change H (A (j+2))=tag at after_
    have opts:=hits j
    change H (A j)=k-1 ∨ H (A j)=k at opts
    by_cases cut:τ^2 < 2^L
    · simp [tag,cut] at old after_
      change (if τ^2 < 2^L then _ else _) at ord
      rw [if_pos cut] at ord
      exact (not_lt_of_ge ord) (shifted_label_order c.unit.1 T kp kl det read_ (opts.resolve_left old) after_)
    · simp [tag,cut] at old after_
      change (if τ^2 < 2^L then _ else _) at ord
      rw [if_neg cut] at ord
      exact (not_lt_of_ge ord) (shifted_label_order c.unit.1 T kp kl det read_ after_ (opts.resolve_right old))
  obtain ⟨s,bound,other,all_⟩:=label_cutoff qp (fun b N h=>budget b q N qp ql h) step forbid
  refine ⟨H,b,r+s,walk,read_,fit,hits,inc,between,?_,other,?_⟩
  · change T+A (r+s) < 2*(T+A (r+0))+2*q+C at bound
    simp only [Nat.add_zero] at bound
    change T+A (r+s) < 2*T+18*L+(2*N+C+36)
    omega
  · intro i late_
    have hi:s ≤ i-r:=by omega
    have now:=all_ (i-r) hi
    dsimp only [E] at now
    rwa [show r+(i-r)=i by omega,show r+(i-r+1)=i+1 by omega] at now
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FareyRefinementTraces
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap
inductive Refinement : ℤ→ℕ→ℤ→ℕ→Prop
  | initial : Refinement 1 5 1 6
  | lower {a b:ℤ} {m n:ℕ} : Refinement a m b n → Refinement (a+b) (m+n) b n
  | upper {a b:ℤ} {m n:ℕ} : Refinement a m b n → Refinement a m (a+b) (m+n)
def christoffelTrace (a:ℤ) (m:ℕ):ℤ:=trace (matrixWord (word a m))
structure TraceInvariants (a:ℤ) (m:ℕ) (b:ℤ) (n:ℕ):Prop where
  mp:5 ≤ m
  np:5 ≤ n
  anum:1 ≤ a
  bnum:1 ≤ b
  aban:a < m
  bban:b < n
  det:a*n-b*m=1
  odd:(m:ℤ)%2=1 ∨ (n:ℤ)%2=1
  x4:4 ≤ christoffelTrace a m
  y4:4 ≤ christoffelTrace b n
  zmax:max (christoffelTrace a m) (christoffelTrace b n) ≤ christoffelTrace (a+b) (m+n)
  fricke:FrickeFive (christoffelTrace a m) (christoffelTrace b n) (christoffelTrace (a+b) (m+n))
  xp:christoffelTrace a m%2=1-(m:ℤ)%2
  yp:christoffelTrace b n%2=1-(n:ℤ)%2
  zp:christoffelTrace (a+b) (m+n)%2=1-((m:ℤ)+n)%2
set_option maxHeartbeats 1500000 in
theorem child_traces {a b:ℤ} {m n:ℕ} (v:TraceInvariants a m b n):
    TraceInvariants (a+b) (m+n) b n ∧ TraceInvariants a m (a+b) (m+n):=by
  obtain ⟨mp,np,ap,bp,ab,bb,det,odd,x4,y4,zmax,fr,xp,yp,zp⟩:=v
  have mpos:0 < m:=by omega
  have npos:0 < n:=by omega
  have len:((m+n:ℕ):ℤ)=(m:ℤ)+n:=by push_cast;rfl
  obtain ⟨d1,d2⟩:=fareyCounts det
  have d1':(a+b)*n-b*((m+n:ℕ):ℤ)=1:=len ▸ d1
  have d2':a*((m+n:ℕ):ℤ)-(a+b)*m=1:=len ▸ d2
  have ht:=mediant_traces det mpos npos
  have lc:= (mediant_traces d1' (by omega) npos).1
  have uc:= (mediant_traces d2' mpos (by omega)).1
  have xval:christoffelTrace ((a+b)+b) ((m+n)+n)=christoffelTrace b n*christoffelTrace (a+b) (m+n)-christoffelTrace a m:=by
    dsimp only [christoffelTrace];rw [lc];exact ht.2.1
  have yval:christoffelTrace (a+(a+b)) (m+(m+n))=christoffelTrace a m*christoffelTrace (a+b) (m+n)-christoffelTrace b n:=by
    dsimp only [christoffelTrace];rw [uc];exact ht.2.2
  obtain ⟨f1,f2⟩:=mutateFricke fr
  obtain ⟨g1,g2⟩:=growingTraces (show 3 ≤ min (christoffelTrace a m) (christoffelTrace b n) from le_min (by omega) (by omega)) zmax
  obtain ⟨p1,p2⟩:=parityMutation odd xp yp zp
  have z4:=x4.trans ((max_le_iff.mp zmax).1)
  have ol:((m:ℤ)+n)%2=1 ∨ (n:ℤ)%2=1:=by clear * - odd;omega
  have ou:(m:ℤ)%2=1 ∨ ((m:ℤ)+n)%2=1:=by clear * - odd;omega
  constructor
  · refine ⟨by omega,np,by omega,bp,by omega,bb,d1',len ▸ ol,z4,y4,?_,?_,len ▸ zp,yp,?_⟩
    · rwa [xval]
    · rwa [xval]
    · rw [xval,len,show (m:ℤ)+n+n=m+2*n by ring];exact p1
  · refine ⟨mp,by omega,ap,by omega,ab,by omega,d2',len ▸ ou,x4,z4,?_,?_,xp,len ▸ zp,?_⟩
    · rwa [yval]
    · rwa [yval]
    · rw [yval,len,show (m:ℤ)+(m+n)=2*m+n by ring];exact p2
theorem Refinement.invariants {a b:ℤ} {m n:ℕ} (v:Refinement a m b n):TraceInvariants a m b n:=by
  induction v with
  | initial=>
    obtain ⟨x,y,z⟩:=initial_traces
    constructor <;> norm_num [christoffelTrace,FrickeFive,x,y,z]
  | lower _ ih=>exact (child_traces ih).1
  | upper _ ih=>exact (child_traces ih).2
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FareyContactIsolation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap Set
open OMA.S_oeis_a048820
theorem Refinement.band {a b:ℤ} {m n:ℕ} (v:Refinement a m b n):
    5*a ≤ m ∧ (m:ℤ) ≤ 6*a ∧ 5*b ≤ n ∧ (n:ℤ) ≤ 6*b:=by
  induction v with
  | initial=>decide
  | lower _ ih=>push_cast;omega
  | upper _ ih=>push_cast;omega
theorem refinement_contact_isolation_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
  obtain ⟨C,all_⟩:=directed_return_isolation_interior hf c
  refine ⟨C,?_⟩
  intro T α v ref irr legal L k τ
  have h:=ref.invariants
  obtain ⟨a5,_,_,b6⟩:=ref.band
  have a':5*(v.a:ℝ) ≤ v.m:=by exact_mod_cast a5
  have b':(v.n:ℝ) ≤ 6*v.b:=by exact_mod_cast b6
  have mp:0 < (v.m:ℝ):=by exact_mod_cast v.mp
  have np:0 < (v.n:ℝ):=by exact_mod_cast v.np
  have lo:1 ≤ 6*α:=by
    apply (le_of_mul_le_mul_left (a:=(v.n:ℝ)) _ np)
    nlinarith only [v.down,b']
  have hi:6*α ≤ 5:=by
    apply (le_of_mul_le_mul_left (a:=(v.m:ℝ)) _ mp)
    nlinarith only [v.up,a',mp]
  have tz:0 ≤ christoffelTrace k L:=(show 0 ≤ christoffelTrace v.a v.m by have:=h.x4;omega).trans ((max_le_iff.mp h.zmax).1)
  have cast_:(τ:ℤ)=christoffelTrace k L:=Int.toNat_of_nonneg tz
  have parity:τ%2=1-L%2:=by
    have par:=h.zp
    have len:((L:ℕ):ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
    change christoffelTrace k L%2=1-((v.m:ℤ)+v.n)%2 at par
    rw [←cast_,←len] at par
    omega
  apply all_ T v τ irr legal
  · have:=h.anum;have:=h.bnum;omega
  · dsimp [k,L];push_cast;have:=h.aban;have:=h.bban;omega
  · have:=h.mp;omega
  · have:=h.mp;have:=h.np;omega
  · exact lo
  · exact hi
  · exact h.x4
  · exact h.y4
  · exact cast_.symm
  · rw [cast_];exact h.fricke
  · rw [cast_];exact h.zmax
  · exact parity
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- MediantWindowCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem quotient_remainder {x z L r:ℤ} (lp:0 < L) (lo:0 ≤ r) (hi:r < L) (eq:x=z*L+r):x/L=z:=by
  apply (Int.ediv_eq_iff_of_pos lp).mpr
  constructor <;> nlinarith only [eq,lo,hi]
theorem full_profile {k L h:ℤ} (lp:0 < L) (hz:0 ≤ h) (hl:h < L):profile k L h L=k:=by
  exact quotient_remainder lp hz hl (by ring)
theorem central_final_profile {k L h:ℤ} (kp:0 < k) (kl:k < L) (tag:central k h):
    profile k L h (L-1)=(if h=k then k else k-1):=by
  rcases tag with rfl|rfl
  · rw [if_neg (show k-1≠k by omega)]
    exact quotient_remainder (kp.trans kl) (r:=L-1) (by omega) (by omega) (by ring)
  · rw [if_pos rfl]
    exact quotient_remainder (kp.trans kl) (r:=0) le_rfl (kp.trans kl) (by ring)
theorem mediant_window {k a m:ℤ} {L:ℕ} (large:2≤L) (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {Q:ℕ→ℤ}
    (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h) (p:ℕ):
    subcounts Q p L=k ∨ central k (H (p+1)) ∧
      subcounts Q p L=subcounts Q p 1+(if H (p+1)=k then k else k-1):=by
  have jo:=subcounts_join Q p 1 (L-1)
  rw [show 1+(L-1)=L by omega] at jo
  have back:=read_ (p+1) (L-1) (by omega)
  rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one] at back
  rcases continuation kp kl det walk p with eq|⟨_,tag⟩
  · left
    rw [←eq,shifted_profile (kp.trans kl),sub_add_cancel,full_profile (kp.trans kl) (walk p).1 (walk p).2.1] at back
    have one:=read_ p 1 (by omega)
    rw [Nat.cast_one] at one
    omega
  · exact Or.inr ⟨tag,by rw [←jo,←back,central_final_profile kp kl tag]⟩
theorem incoming_return_count {m n L:ℕ} (mp:0 < m) (np:0 < n) (len:L=m+n) {a b k:ℤ}
    (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L) (dual:k*n=b*L+1)
    {Q:ℕ→ℤ} {H:ℕ→ℤ} (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h)
    (p:ℕ) (tag:central k (H p)):
    let q:=if H p=k then m else n
    subcounts Q (p+(q-1)) 1=(if H p=k then 1 else 0):=by
  intro q
  have lp:=kp.trans kl
  rcases tag with lo|hi
  · have neq:H p≠k:=by omega
    change subcounts Q (p+((if H p=k then m else n)-1)) 1=_
    rw [if_neg neq,if_neg neq]
    have top:=read_ p n (by omega)
    have prev:=read_ p (n-1) (by omega)
    rw [lo] at top prev
    rw [Nat.cast_sub np,Nat.cast_one] at prev
    have t:profile k L (k-1) n=b:=quotient_remainder lp kp.le kl (by linear_combination dual)
    have s:profile k L (k-1) ((n:ℤ)-1)=b:=quotient_remainder lp (r:=0) le_rfl lp (by linear_combination dual)
    have jo:=subcounts_join Q p (n-1) 1
    rw [show n-1+1=n by omega] at jo
    omega
  · change subcounts Q (p+((if H p=k then m else n)-1)) 1=_
    rw [if_pos hi,if_pos hi]
    have top:=read_ p m (by omega)
    have prev:=read_ p (m-1) (by omega)
    rw [hi] at top prev
    rw [Nat.cast_sub mp,Nat.cast_one] at prev
    have t:profile k L k m=a:=quotient_remainder lp (r:=k-1) (by omega) (by omega) (by linear_combination det)
    have s:profile k L k ((m:ℤ)-1)=a-1:=quotient_remainder lp (r:=(L:ℤ)-1) (by omega) (by omega) (by linear_combination det)
    have jo:=subcounts_join Q p (m-1) 1
    rw [show m-1+1=m by omega] at jo
    omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- IsolatedMediantCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
theorem central_predecessor {A:ℕ→ℕ} (inc:StrictMono A) {H:ℕ→ℤ} {k:ℤ}
    (empty_:∀i j,A i < j → j < A (i+1) → ¬central k (H j)) {p s:ℕ} (late:A s ≤ p) (tag:central k (H (p+1))):
    ∃i,s ≤ i ∧ A (i+1)=p+1:=by
  have unbounded (j:ℕ):j ≤ A j:=by
    induction j with
    | zero=>omega
    | succ j ih=>exact Nat.succ_le_of_lt (ih.trans_lt (inc (Nat.lt_succ_self j)))
  have hit:∃j,p+1 ≤ A j:=⟨p+1,unbounded _⟩
  let r:=Nat.find hit
  have stop:p+1 ≤ A r:=Nat.find_spec hit
  have sr:s<r:=by
    by_contra! h
    exact (not_lt_of_ge (inc.monotone h)) (by omega)
  obtain ⟨i,eq⟩:=Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have prev:¬p+1 ≤ A i:=Nat.find_min hit (show i<r by omega)
  have cap:p+1 ≤ A (i+1):=by simpa only [eq] using stop
  refine ⟨i,by omega,le_antisymm ?_ cap⟩
  by_contra! interior
  exact empty_ i (p+1) (by omega) interior tag
theorem isolated_mediant_counts {m n L:ℕ} (mp:0 < m) (np:0 < n) (len:L=m+n) {a b k:ℤ}
    (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L) (dual:k*n=b*L+1)
    {Q:ℕ→ℤ} {H:ℕ→ℤ} (walk:Walk k L H) (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h)
    {A:ℕ→ℕ} (inc:StrictMono A) (hits:∀i,central k (H (A i)))
    (empty_:∀i j,A i < j → j < A (i+1) → ¬central k (H j))
    (step:∀i,A (i+1)=A i+(if H (A i)=k then m else n)) (high:Bool) (s:ℕ)
    (isolate:∀i ≥ s,let tag:=if high then k else k-1;¬(H (A i)=tag ∧ H (A (i+1))=tag)):
    ∀p ≥ A s,if high then k-1 ≤ subcounts Q p L ∧ subcounts Q p L ≤ k
      else k ≤ subcounts Q p L ∧ subcounts Q p L ≤ k+1:=by
  intro p late
  rcases mediant_window (by omega : 2 ≤ L) kp kl det walk read_ p with balanced|⟨tag,count⟩
  · rw [balanced];cases high <;> simp
  obtain ⟨i,si,eq⟩:=central_predecessor inc empty_ late tag
  let q:=if H (A i)=k then m else n
  have qp:0 < q:=by dsimp[q];split <;>omega
  have time:A i+q=p+1:=(step i).symm.trans eq
  have last:=incoming_return_count mp np len kp kl det dual read_ (A i) (hits i)
  change subcounts Q (A i+(q-1)) 1=(if H (A i)=k then 1 else 0) at last
  rw [show A i+(q-1)=p by omega] at last
  rw [last,←eq] at count
  have prev:=hits i
  have next:=hits (i+1)
  have ban:=isolate i si
  have ne:k-1 ≠ k:=by omega
  cases high <;> rcases prev with u|u <;> rcases next with v|v <;> simp [u,v,ne] at count ban ⊢ <;> omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- NonrecordCountExtension
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set
theorem mechanical_total {α:ℝ} {P:ℕ→ℤ} {h:ℕ} (word:mechanicalPrefix α P h):
    ⌊(h:ℝ)*α⌋ ≤ P h ∧ P h ≤ ⌈(h:ℝ)*α⌉:=by
  obtain ⟨β,int,total⟩:=word
  rw [←total h le_rfl]
  constructor
  · exact Int.floor_mono (by linarith [int.1])
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith only [int.2,Int.le_ceil ((h:ℝ)*α)]
theorem extend_short_counts {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} {S:ℕ}
    (mS:v.m ≤ S) (nS:v.n ≤ S) (base:shortCounts α Q (S+1)):shortCounts α Q (v.m+v.n):=by
  have at_ (h:ℕ) (bound:h < v.m+v.n):∀t,0 < h → ⌊(h:ℝ)*α⌋ ≤ subcounts Q t h ∧ subcounts Q t h ≤ ⌈(h:ℝ)*α⌉:=by
    induction h using Nat.strong_induction_on with
    | h h ih=>
      intro t hp
      by_cases small:h ≤ S
      · exact base t h hp (by omega)
      have all_:shortCounts α Q h:=fun t d dp dh=>ih d dh (by omega) t dp
      exact mechanical_total (v.no_forbidden_between irr (by omega) (by omega) bound (by simp [subcounts]) (all_.proper t))
  exact fun t h hp bound=>at_ h bound t hp
theorem shifted_zero_counts (s:ℕ→Bool) (T p h:ℕ):
    subcounts (zeroPrefix (fun i=>s (T+i))) p h=subcounts (zeroPrefix s) (T+p) h:=by
  induction h with
  | zero=>simp [subcounts]
  | succ h ih=>
    have x:=zero_delta (fun i=>s (T+i)) p h
    have y:=zero_delta s (T+p) h
    rw [Nat.add_assoc] at y
    omega
def upperChild {α:ℝ} (v:FareyBracket α) (below:((v.m+v.n:ℕ):ℝ)*α < (v.a+v.b:ℤ)):FareyBracket α where
  a:=v.a+v.b
  b:=v.b
  m:=v.m+v.n
  n:=v.n
  mp:=by have:=v.mp;omega
  np:=v.np
  det:=by push_cast;linear_combination v.det
  up:=by push_cast at below ⊢;linarith
  up_lt:=by push_cast;nlinarith only [v.up_lt,v.down]
  down:=v.down
  down_lt:=v.down_lt
def lowerChild {α:ℝ} (v:FareyBracket α) (above:((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α):FareyBracket α where
  a:=v.a
  b:=v.a+v.b
  m:=v.m
  n:=v.m+v.n
  mp:=v.mp
  np:=by have:=v.np;omega
  det:=by push_cast;linear_combination v.det
  up:=v.up
  up_lt:=v.up_lt
  down:=by push_cast at above ⊢;linarith
  down_lt:=by push_cast;nlinarith only [v.down_lt,v.up]
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- QuantitativeFareyStep
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel Set OMA.S_oeis_a048820
theorem record_step_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    (τ^2 < 2^L ↔ (k:ℝ) < (L:ℝ)*α) →
    ∃(T':ℕ) (w:FareyBracket α),T ≤ T' ∧ T' < 2*T+18*L+C ∧
      (if τ^2 < 2^L then w.a=v.a ∧ w.m=v.m ∧ w.b=k ∧ w.n=L
        else w.a=k ∧ w.m=L ∧ w.b=v.b ∧ w.n=v.n) ∧
      Refinement w.a w.m w.b w.n ∧ shortCounts α (zeroPrefix (fun j=>bit x (T'+j))) (w.m+w.n):=by
  obtain ⟨C,cut⟩:=refinement_contact_isolation_interior hf c
  refine ⟨C,?_⟩
  intro T α v ref irr legal L k τ direction
  obtain ⟨H,b,s,walk,read_,_,hits,inc,empty_,time,_,ban⟩:=cut T v ref irr legal
  let A:=visits H k v.m v.n b
  let Q:=zeroPrefix (fun j=>bit x (T+j))
  let S:=T+A s
  have time':S < 2*T+18*L+C:=time
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  have dual:k*(v.n:ℤ)=v.b*(L:ℤ)+1:=by rw [len];dsimp[k];linear_combination v.det
  have h:=ref.invariants
  have kp:0 < k:=by dsimp[k];have:=h.anum;have:=h.bnum;omega
  have kl:k < (L:ℤ):=by rw [len];dsimp[k];have:=h.aban;have:=h.bban;omega
  have lp:0 < L:=by dsimp[L];have:=v.mp;omega
  have ne:(L:ℝ)*α ≠ k:=sub_ne_zero.mp (Pair.nonzero_error irr lp k)
  have shift (p r:ℕ):subcounts (zeroPrefix (fun j=>bit x (S+j))) p r=subcounts Q (A s+p) r:=by
    rw [shifted_zero_counts (bit x),show Q=zeroPrefix (fun j=>bit x (T+j)) from rfl,shifted_zero_counts (bit x)]
    dsimp [S];rw [Nat.add_assoc]
  let high:=decide (¬τ^2 < 2^L)
  have same:(if high then k else k-1)=(if τ^2 < 2^L then k-1 else k):=by by_cases h:τ^2 < 2^L <;> simp [high,h]
  have exclude:∀i≥s,let tag:=if high then k else k-1;¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
    intro i late;dsimp only;rw [same];exact ban i late
  have counts:=isolated_mediant_counts v.mp v.np (L:=L) rfl kp kl det dual walk read_ inc hits empty_
    (show ∀i,A (i+1)=A i+(if H (A i)=k then v.m else v.n) from fun _=>rfl) high s exclude
  have base (floorBound:∀p,⌊(L:ℝ)*α⌋ ≤ subcounts Q (A s+p) L ∧ subcounts Q (A s+p) L ≤ ⌈(L:ℝ)*α⌉):
      shortCounts α (zeroPrefix (fun j=>bit x (S+j))) (L+1):=by
    intro p r rp fit
    rw [shift]
    by_cases eq:r=L
    · simpa only [eq] using floorBound p
    · exact legal _ _ rp (by change r < L;omega)
  have Tle:T≤S:=by dsimp[S];omega
  by_cases low:τ^2 < 2^L
  · have above:((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α:=direction.mp low
    let w:=lowerChild v above
    have floor:⌊(L:ℝ)*α⌋=k:=w.ends.2
    have ceil:⌈(L:ℝ)*α⌉=k+1:=(FareyBracket.ceil_floor_gap irr lp).trans (by rw [floor])
    refine ⟨S,w,Tle,time',by simp [low,w,lowerChild,L,k],Refinement.upper ref,?_⟩
    apply extend_short_counts w irr (S:=L) (by dsimp [w,lowerChild,L];omega) le_rfl
    apply base
    intro p
    have c:=counts (A s+p) (by change A s≤A s+p;omega)
    simpa only [high,low,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,floor,ceil] using c
  · have below:((v.m+v.n:ℕ):ℝ)*α < ((v.a+v.b:ℤ):ℝ):=lt_of_le_of_ne (le_of_not_gt (fun a=>low (direction.mpr a))) ne
    let w:=upperChild v below
    have ceil:⌈(L:ℝ)*α⌉=k:=w.ends.1
    have floor:⌊(L:ℝ)*α⌋=k-1:=by have gap:=FareyBracket.ceil_floor_gap irr lp;omega
    refine ⟨S,w,Tle,time',by simp [low,w,upperChild,L,k],Refinement.lower ref,?_⟩
    apply extend_short_counts w irr (S:=L) le_rfl (by dsimp [w,upperChild,L];omega)
    apply base
    intro p
    have c:=counts (A s+p) (by change A s≤A s+p;omega)
    simpa only [high,low,not_false_eq_true,decide_true,if_true,floor,ceil] using c
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FastChordWeights
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def adjacentWeights (n j:ℕ):Frac×Frac:=match n with
  | 0=>(weights 0 j,weights 0 (j+1))
  | n+1=>let p:=adjacentWeights n (j/2)
         let sum:=add p.1 p.2
         if j%2=0 then (p.1,sum) else (sum,p.2)
theorem adjacent_eq (n j:ℕ):adjacentWeights n j=(weights n j,weights n (j+1)):=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    rw [adjacentWeights,ih]
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have nxt:(j+1)%2≠0:=by omega
      have div:(j+1)/2=j/2:=by omega
      simp [weights,h,nxt,div]
    · have nxt:(j+1)%2=0:=by omega
      have div:(j+1)/2=j/2+1:=by omega
      simp [weights,h,nxt,div]
def fastAbove (N l j k:ℕ):Prop:=
  let L:=(adjacentWeights N l).1;let J:=(adjacentWeights N j).1;let R:=(adjacentWeights N k).1
  let a:=((j:ℤ)+1-l)*det L R;let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧ a*J.1 < b*R.1 ∧ a*J.2≤b*R.2
instance (N l j k:ℕ):Decidable (fastAbove N l j k):=by unfold fastAbove;infer_instance
theorem fast_sound {N l j k:ℕ} (h:fastAbove N l j k):above N l j k:=by
  simpa only [fastAbove,above,adjacent_eq] using h
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CriticalWordBatch0
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair33 : ∀ a:Fin 32,fastAbove 14 0 (7616+a.val) 7663:=by decide +kernel
theorem forbid_pair33 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 9≠238:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_pair33 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair43 : ∀ a:Fin 64,fastAbove 16 30687 (31616+a.val) 31711:=by decide +kernel
theorem forbid_pair43 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 10≠494:=
  exclude_short (h:=6) (fun a=>fast_sound (cert_pair43 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair55 : ∀ a:Fin 16,fastAbove 17 64479 (64480+a.val) 96190:=by decide +kernel
theorem forbid_pair55 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 13≠4030:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_pair55 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair53 : ∀ a:Fin 128,fastAbove 18 126910 (128768+a.val) 128958:=by decide +kernel
theorem forbid_pair53 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 11≠1006:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_pair53 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_shortGap : ∀ a:Fin 32,fastAbove 23 4126655 (4126656+a.val) 6156158:=by decide +kernel
theorem forbid_shortGap {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 18≠128958:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_shortGap a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps22 : ∀ a:Fin 8,fastAbove 42 2163555679727 (2163555679728+a.val) 3227599731679:=by decide +kernel
theorem forbid_gaps22 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 39≠270444459966:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps22 a)) free_
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CriticalWordBatch1
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_longGap : ∀ a:Fin 256,fastAbove 44 8237470179067 (8512348085760+a.val) 8512348086139:=by decide +kernel
theorem forbid_longGap {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 36≠33251359710:=
  exclude_short (h:=8) (fun a=>fast_sound (cert_longGap a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps32 : ∀ a:Fin 8,fastAbove 47 69233764974063 (69233764974064+a.val) 69233781751279:=by decide +kernel
theorem forbid_gaps32 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 44≠8654220621758:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps32 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps23 : ∀ a:Fin 16,fastAbove 48 138467563502559 (138467563502560+a.val) 206566382827454:=by decide +kernel
theorem forbid_gaps23 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 44≠8654222718910:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps23 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps42 : ∀ a:Fin 8,fastAbove 52 2215480462392815 (2215480462392816+a.val) 2215480479170031:=by decide +kernel
theorem forbid_gaps42 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935057799102:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps42 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps33 : ∀ a:Fin 16,fastAbove 53 4430960958340063 (4430960958340064+a.val) 4430962032081887:=by decide +kernel
theorem forbid_gaps33 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935059896254:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps33 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps24 : ∀ a:Fin 32,fastAbove 54 8861924064163775 (8861924064163776+a.val) 13220248500957054:=by decide +kernel
theorem forbid_gaps24 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935127005118:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_gaps24 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps52 : ∀ a:Fin 8,fastAbove 57 70895374779792879 (70895374779792880+a.val) 70895374796570095:=by decide +kernel
theorem forbid_gaps52 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921847474110:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps52 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps43 : ∀ a:Fin 16,fastAbove 58 141790749593140191 (141790749593140192+a.val) 141790750666882015:=by decide +kernel
theorem forbid_gaps43 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921849571262:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps43 a)) free_
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CriticalWordBatch2
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps34 : ∀ a:Fin 128,fastAbove 61 1134326005335056123 (1134326005335056128+a.val) 1134326280212963067:=by decide +kernel
theorem forbid_gaps34 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921916680126:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps34 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps62 : ∀ a:Fin 8,fastAbove 62 2268651992936594927 (2268651992936594928+a.val) 2268651992953372143:=by decide +kernel
theorem forbid_gaps62 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499117074366:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps62 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps53 : ∀ a:Fin 16,fastAbove 63 4537303985906744287 (4537303985906744288+a.val) 4537303986980486111:=by decide +kernel
theorem forbid_gaps53 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499119171518:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps53 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps44 : ∀ a:Fin 128,fastAbove 66 36298431895843888891 (36298431895843888896+a.val) 36298432170721795835:=by decide +kernel
theorem forbid_gaps44 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499186280382:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps44 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps63 : ∀ a:Fin 16,fastAbove 68 145193727547942075359 (145193727547942075360+a.val) 145193727549015817183:=by decide +kernel
theorem forbid_gaps63 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 64≠9074607971746379710:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps63 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps54 : ∀ a:Fin 128,fastAbove 71 1161549820392126537467 (1161549820392126537472+a.val) 1161549820667004444411:=by decide +kernel
theorem forbid_gaps54 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 64≠9074607971813488574:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps54 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps64 : ∀ a:Fin 128,fastAbove 76 37169594252273171291899 (37169594252273171291904+a.val) 37169594252548049198843:=by decide +kernel
theorem forbid_gaps64 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 69≠290387455095884150718:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps64 a)) free_
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps66 : ∀ a:Fin 1,fastAbove 79 292634387535315725121503 (297356754018185370335166+a.val) 297356754018185370335199:=by decide +kernel
theorem forbid_gaps66 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 79≠297356754018185370335166:=
  exclude_short (h:=0) (fun a=>fast_sound (cert_gaps66 a)) free_
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CriticalDigitMotifs
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Bisection
def motifs : List (ℕ×ℕ):=[(9,238),(10,494),(13,4030),(11,1006),(18,128958),(39,270444459966),(36,33251359710),(44,8654220621758),(44,8654222718910),(49,276935057799102),(49,276935059896254),(49,276935127005118),(54,8861921847474110),(54,8861921849571262),(54,8861921916680126),(59,283581499117074366),(59,283581499119171518),(59,283581499186280382),(64,9074607971746379710),(64,9074607971813488574),(69,290387455095884150718),(79,297356754018185370335166)]
def avoidsMotifs (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,∀ kw∈motifs,block s m kw.1≠kw.2
theorem maximum_motifs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    avoidsMotifs (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,?_⟩
  intro m late kw mem
  have clear_:=all_ m late
  simp only [motifs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forbid_pair33 clear_
  · exact forbid_pair43 clear_
  · exact forbid_pair55 clear_
  · exact forbid_pair53 clear_
  · exact forbid_shortGap clear_
  · exact forbid_gaps22 clear_
  · exact forbid_longGap clear_
  · exact forbid_gaps32 clear_
  · exact forbid_gaps23 clear_
  · exact forbid_gaps42 clear_
  · exact forbid_gaps33 clear_
  · exact forbid_gaps24 clear_
  · exact forbid_gaps52 clear_
  · exact forbid_gaps43 clear_
  · exact forbid_gaps34 clear_
  · exact forbid_gaps62 clear_
  · exact forbid_gaps53 clear_
  · exact forbid_gaps44 clear_
  · exact forbid_gaps63 clear_
  · exact forbid_gaps54 clear_
  · exact forbid_gaps64 clear_
  · exact forbid_gaps66 clear_
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- InitialFactorTable
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiLocalSlopes.Mesh
def part (w n j k:ℕ):ℕ:=w/2^(n-(j+k))%2^k
theorem block_part (s:ℕ→Bool) (b n j k:ℕ) (fit:j+k ≤ n):
    part (block s b n) n j k=block s (b+j) k:=by
  let d:=n-(j+k)
  have whole:=block_append s b (j+k) d
  have remain:=block_lt s (b+(j+k)) d
  have low:0 < 2^d:=Nat.two_pow_pos _
  have px:block s b n/2^d=block s b (j+k):=by
    rw [show n=j+k+d by dsimp[d];omega,whole,Nat.mul_add_div low,Nat.div_eq_of_lt remain,Nat.add_zero]
  unfold part
  change (block s b n/2^d)%2^k=_
  rw [px,block_append,Nat.mul_add_mod,Nat.mod_eq_of_lt (block_lt ..)]
def zeros : ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,w=>zeros n (w/2)+(if w%2=0 then 1 else 0)
theorem zeros_block (s:ℕ→Bool) (b n:ℕ):(zeros n (block s b n):ℤ)=subcounts (zeroPrefix s) b n:=by
  induction n with
  | zero=>simp [zeros,subcounts]
  | succ n ih=>
    have d:=zero_delta s b n
    have div (r:ℕ) (h:r<2):(2*block s b n+r)/2=block s b n:=by omega
    have rem (r:ℕ) (h:r<2):(2*block s b n+r)%2=r:=by omega
    cases tag:s (b+n) <;> simp only [zeros,block.eq_2,tag,Bool.false_eq_true,if_true,if_false,div 0 (by decide),div 1 (by decide),rem 0 (by decide),rem 1 (by decide),Nat.cast_add,Nat.cast_one,Nat.cast_zero] at d ⊢ <;>norm_num at * <;>omega
def initialForbidden:List (ℕ×ℕ):=[(3,4),(3,2),(4,6),(7,63),(9,238),(10,494),(11,1006),(6,0),(6,63)]
def initialPass (w:ℕ):Bool:=initialForbidden.all (fun v=>(List.range (13-v.1)).all (fun j=>part w 12 j v.1 != v.2))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem initial_table:∀w:Fin 4096,initialPass w.val=true →
    (∀h:Fin 6,zeros h.val (part w.val 12 6 h.val)≤1) ∧
    1≤zeros 6 (part w.val 12 6 6) ∧ zeros 6 (part w.val 12 6 6)≤2:=by decide +kernel
theorem mixed_six_blocks {s:ℕ→Bool} {b:ℕ} (mixed:Mixed s b (b+6)):
    block s b 6≠0 ∧ block s b 6≠63:=by
  have bit_ (i:ℕ) (fit:i<6):part (block s b 6) 6 i 1=(if s (b+i) then 1 else 0):=by
    rw [block_part _ _ _ _ _ (by omega)];simp [block]
  have zeros6:∀i:Fin 6,part 0 6 i.val 1=0:=by decide
  have ones6:∀i:Fin 6,part 63 6 i.val 1=1:=by decide
  constructor
  · intro eq
    obtain ⟨j,jb,ju,sym⟩:=mixed true
    have bit:=bit_ (j-b) (by omega)
    rw [eq,Nat.add_sub_of_le jb,sym,if_pos rfl,zeros6 ⟨_,by omega⟩] at bit
    omega
  · intro eq
    obtain ⟨j,jb,ju,sym⟩:=mixed false
    have bit:=bit_ (j-b) (by omega)
    rw [eq,Nat.add_sub_of_le jb,sym,if_neg (by decide),ones6 ⟨_,by omega⟩] at bit
    omega
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ForbiddenExteriorCopies
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
open Rauzy
open scoped Classical
noncomputable section
def upperFailure {α:ℝ} (v:FareyBracket α):Prop:=((v.m+v.n:ℕ):ℝ)*α < (v.a+v.b:ℤ)
def contextSpan {α:ℝ} (v:FareyBracket α):ℕ:=if v.upperFailure then v.m else v.n
def contextOffset {α:ℝ} (v:FareyBracket α):ℤ:=if v.upperFailure then 1 else -1
theorem exterior_offset {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} {t:ℕ}
    (short:shortCounts α Q (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts Q t) (v.m+v.n))
    {r:ℕ} (rp:0 < r) (fit:r < v.contextSpan):
    subcounts Q t r=subcounts Q (t+(v.m+v.n)) r+v.contextOffset ∧
    (r ≤ t → subcounts Q t r=subcounts Q (t-r) r+v.contextOffset):=by
  let L:=v.m+v.n
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have shape:=(v.unique_forbidden_profile irr).2.2 P z (short.proper t) bad
  have outside:=v.forced_exterior irr short bad
  have m:v.m < L:=by dsimp [L];have:=v.np;omega
  have n:v.n < L:=by dsimp [L];have:=v.mp;omega
  have diff:=ceil_floor_gap irr rp
  by_cases side:v.upperFailure
  · rw [contextSpan,if_pos side] at fit
    change (L:ℝ)*α < (v.a+v.b:ℤ) at side
    rw [if_pos side] at shape outside
    have a:=shape r (fit.trans m).le
    rw [upperProfile,if_neg rp.ne',if_neg (fit.trans m).ne] at a
    obtain ⟨b,c⟩:=outside r rp fit
    change subcounts Q (t+L) r=⌊(r:ℝ)*α⌋ at b
    change P r=_ at a
    change P r=subcounts Q (t+L) r+v.contextOffset ∧ (r≤t → P r=subcounts Q (t-r) r+v.contextOffset)
    simp only [contextOffset,if_pos (show v.upperFailure from side)]
    exact ⟨by omega,fun h=>by have:=c h;omega⟩
  · rw [contextSpan,if_neg side] at fit
    change ¬(L:ℝ)*α < (v.a+v.b:ℤ) at side
    rw [if_neg side] at shape outside
    have a:=shape r (fit.trans n).le
    rw [lowerProfile,if_neg rp.ne',if_neg (fit.trans n).ne] at a
    obtain ⟨b,c⟩:=outside r rp fit
    change subcounts Q (t+L) r=⌈(r:ℝ)*α⌉ at b
    change P r=_ at a
    change P r=subcounts Q (t+L) r+v.contextOffset ∧ (r≤t → P r=subcounts Q (t-r) r+v.contextOffset)
    simp only [contextOffset,if_neg (show ¬v.upperFailure from side)]
    exact ⟨by omega,fun h=>by have:=c h;omega⟩
theorem exterior_matching_digits {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    {r:ℕ} (rp:0 < r) (fit:r+1 < v.contextSpan):
    s (t+r)=s (t+(v.m+v.n)+r) ∧ (r+1≤t → s (t+r)=s (t-(r+1))):=by
  let L:=v.m+v.n
  let Q:=zeroPrefix s
  have ⟨a,b⟩:=v.exterior_offset irr short bad rp (by omega : r<v.contextSpan)
  have ⟨c,d⟩:=v.exterior_offset irr short bad (Nat.succ_pos r) fit
  change subcounts Q t r=subcounts Q (t+L) r+_ at a
  change subcounts Q t (r+1)=subcounts Q (t+L) (r+1)+_ at c
  have u:=zero_delta s t r
  have w:=zero_delta s (t+L) r
  change subcounts Q t (r+1)-subcounts Q t r=_ at u
  change subcounts Q (t+L) (r+1)-subcounts Q (t+L) r=_ at w
  constructor
  · change s (t+r)=s (t+L+r)
    cases i:s (t+r) <;> cases j:s (t+L+r) <;> simp [i,j] at u w ⊢ <;> omega
  · intro rt
    have old:=b (by omega)
    have new_:=d rt
    have one:=zero_delta s (t-(r+1)) 0
    simp only [Nat.add_zero,Nat.zero_add] at one
    have join:=subcounts_join Q (t-(r+1)) 1 r
    rw [show t-(r+1)+1=t-r by omega,Nat.add_comm 1 r] at join
    change subcounts Q t r=subcounts Q (t-r) r+_ at old
    change subcounts Q t (r+1)=subcounts Q (t-(r+1)) (r+1)+_ at new_
    have first:subcounts Q (t-(r+1)) 1=if s (t-(r+1)) then 0 else 1:=by
      simpa [Q,subcounts] using one
    cases i:s (t+r) <;> cases j:s (t-(r+1)) <;> simp [i,j] at u first ⊢ <;> omega
end
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- ForbiddenWindowDigits
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
open Rauzy
open scoped Classical
noncomputable section
def segment (s:ℕ→Bool) (t d:ℕ):List Bool:=List.ofFn (fun i:Fin d=>s (t+i.val))
@[simp] theorem segment_size (s:ℕ→Bool) (t d:ℕ):(segment s t d).length=d:=by simp [segment]
theorem segment_digit (s:ℕ→Bool) (t d i:ℕ) (fit:i < (segment s t d).length):
    (segment s t d)[i]=s (t+i):=by simp [segment]
theorem symmetric_digit {α:ℝ} {s:ℕ→Bool} {t L:ℕ} (short:shortCounts α (zeroPrefix s) L)
    (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L) {i:ℕ} (fit:i < L):
    s (t+i)=s (t+(L-i-1)):=by
  let P:=subcounts (zeroPrefix s) t
  have z:P 0=0:=by simp [P,subcounts]
  have rev:=minimal_forbidden_palindrome z (short.proper t) bad fit
  have f:=zero_delta s t i
  have g:=zero_delta s t (L-i-1)
  rw [show L-i-1+1=L-i by omega] at g
  change P (i+1)-P i=_ at f
  change P (L-i)-P (L-i-1)=_ at g
  cases b:s (t+i) <;> cases c:s (t+(L-i-1)) <;> simp [b,c] at f g ⊢ <;> omega
theorem central_palindrome {α:ℝ} {s:ℕ→Bool} {t L:ℕ} (short:shortCounts α (zeroPrefix s) L)
    (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L):
    (segment s (t+1) (L-2)).reverse=segment s (t+1) (L-2):=by
  apply List.ext_getElem
  · simp
  · intro i a b
    have fit:i < L-2:=by simpa using b
    rw [List.getElem_reverse,segment_digit,segment_digit,segment_size]
    have rev:=symmetric_digit short bad (show i+1 < L by omega)
    simpa only [show t+1+(L-2-1-i)=t+(L-(i+1)-1) by omega,show t+1+i=t+(i+1) by omega] using rev.symm
theorem forbidden_boundary_digits {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (room:1 < v.contextSpan) (late:1≤t):
    (s t=decide (¬v.upperFailure)) ∧ s (t-1)=!(s t) ∧ s (t+(v.m+v.n))=!(s t) ∧
    s (t+(v.m+v.n-1))=s t:=by
  let L:=v.m+v.n
  let Q:=zeroPrefix s
  obtain ⟨a,b⟩:=v.exterior_offset irr short bad (by decide : 0 < 1) room
  have back:=b late
  have count (n:ℕ):subcounts Q n 1=if s n then 0 else 1:=by
    have e:=zero_delta s n 0
    simpa [Q,subcounts] using e
  rw [count,count] at a back
  have rev:s (t+(L-1))=s t:=by
    have lp:0 < L:=by dsimp [L];have:=v.mp;omega
    simpa using (symmetric_digit short bad (show 0 < v.m+v.n from lp)).symm
  change (s t=decide (¬v.upperFailure)) ∧ s (t-1)=!(s t) ∧ s (t+L)=!(s t) ∧ s (t+(L-1))=s t
  change (if s t then (0:ℤ) else 1)=(if s (t+L) then 0 else 1)+v.contextOffset at a
  by_cases side:v.upperFailure <;> cases u:s t <;> cases w:s (t-1) <;> cases z:s (t+L) <;>
    simp [side,u,w,z,contextOffset] at a back ⊢ <;> first | omega | simpa [u] using rev
end
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation
end

section
-- MatchedForbiddenContexts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket
open Rauzy MinkowskiSeparation.Swaps.Distortion
noncomputable section
theorem segment_reads (s:ℕ→Bool) (p L:ℕ):reads s p (segment s p L):=by
  intro i fit
  rw [segment_digit]
theorem matching_exteriors {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t h:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (fit:h+1 < v.contextSpan) (late:h+1 ≤ t):
    let L:=v.m+v.n
    let center:=segment s (t+1) (L-2)
    let C:=center.take h
    C.length=h ∧ reads s (t-1-h) C.reverse ∧ reads s (t+L+1) C:=by
  let L:=v.m+v.n
  let center:=segment s (t+1) (L-2)
  let C:=center.take h
  change C.length=h ∧ reads s (t-1-h) C.reverse ∧ reads s (t+L+1) C
  have span:v.contextSpan < L:=by unfold contextSpan;split <;> dsimp [L] <;> have:=v.mp <;> have:=v.np <;> omega
  have hl:h≤L-2:=by omega
  have len:C.length=h:=by dsimp [C,center];simp [Nat.min_eq_left hl]
  have get (i:ℕ) (hi:i < C.length):C[i]=s (t+1+i):=by
    simp [C,center,segment]
  refine ⟨len,?_,?_⟩
  · intro i cap
    have il:i < h:=by simpa [len] using cap
    let k:=h-1-i
    have kl:k < h:=by dsimp [k];omega
    have l:k+1+1 ≤ t:=by omega
    have p:= (v.exterior_matching_digits irr short bad (r:=k+1) (by omega) (by omega)).2 l
    rw [List.getElem_reverse,get]
    change s (t-1-h+i)=s (t+1+(C.length-1-i))
    rw [len]
    have left:t-1-h+i=t-(k+1+1):=by dsimp [k];omega
    have right:t+1+(h-1-i)=t+(k+1):=by dsimp [k];omega
    rw [left,right];exact p.symm
  · intro i cap
    have il:i < h:=by rwa [len] at cap
    have p:=(v.exterior_matching_digits irr short bad (r:=i+1) (by omega) (by omega)).1
    rw [get]
    change s (t+L+1+i)=s (t+1+i)
    simpa only [show t+L+1+i=t+L+(i+1) by omega,show t+1+i=t+(i+1) by omega] using p.symm
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket
end

section
-- RealizedForbiddenSwap
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap Set OMA.S_oeis_a048820
noncomputable section
theorem actual_forbidden_swap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀(T t h:ℕ) {α:ℝ} (v:FareyBracket α),Irrational α →
      let s:=fun i=>bit x (T+i)
      let L:=v.m+v.n
      let V:=FareyBracket.segment s (t+1) (L-2)
      let C:=matrixWord (V.take h)
      let W:=(matrixWord V).merge (swapWord (s t))
      shortCounts α (zeroPrefix s) L → ¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L →
      h+1 < v.contextSpan → h+1≤t → N≤T+t-1 → 0<C.b → 0<C.c →
      traceTest (C.b*C.c) (W.a+W.d) L (!(s t))=false:=by
  obtain ⟨N,ban⟩:=forbidden_matched_word hf c.unit c.fixed c.nd c.peak
  refine ⟨N,?_⟩
  intro T t h α v irr s L V C W legal bad fit late start cb cc
  let n:=T+t-1
  let d:=L-2
  let m:=n+(2+d)
  have two:2≤L:=by dsimp [L];have:=v.mp;have:=v.np;omega
  obtain ⟨len,past,future⟩:=v.matching_exteriors irr legal bad fit late
  change (List.take h V).length=h at len
  have size:V.length=d:=FareyBracket.segment_size _ _ _
  have pal:V.reverse=V:=FareyBracket.central_palindrome legal bad
  obtain ⟨_,left_,right_,last⟩:=v.forbidden_boundary_digits irr legal bad (by omega : 1 < v.contextSpan) (by omega)
  have first:bit x n=!(s t):=by
    change bit x (T+(t-1))=!(s t) at left_
    exact (show n=T+(t-1) by dsimp [n];omega) ▸ left_
  have next_:bit x (n+1)=s t:=by dsimp [s];congr 1;dsimp [n];omega
  have tail_:bit x m=s t:=by
    change bit x (T+(t+(L-1)))=s t at last
    exact (show m=T+(t+(L-1)) by dsimp [m,n,d];omega) ▸ last
  have after_:bit x (m+1)=!(s t):=by
    change bit x (T+(t+L))=!(s t) at right_
    exact (show m+1=T+(t+L) by dsimp [m,n,d];omega) ▸ right_
  have middle:digitsMatrix (bit x) (n+2) d=matrixWord V:=by
    have hit:=reads_matrix (FareyBracket.segment_reads s (t+1) d)
    change digitsMatrix s (t+1) V.length=matrixWord V at hit
    rw [size,digits_shift] at hit
    rwa [show n+2=T+(t+1) by dsimp [n];omega]
  have leftmat:digitsMatrix (bit x) (n-h) h=matrixWord (V.take h).reverse:=by
    have eq:=reads_matrix past
    change digitsMatrix s (t-1-h) (V.take h).reverse.length=matrixWord (V.take h).reverse at eq
    rw [List.length_reverse,len,digits_shift] at eq
    rwa [show n-h=T+(t-1-h) by dsimp [n];omega]
  have rightmat:digitsMatrix (bit x) (m+2) h=C:=by
    have eq:=reads_matrix future
    change digitsMatrix s (t+L+1) (V.take h).length=C at eq
    rw [len,digits_shift] at eq
    rwa [show m+2=T+(t+L+1) by dsimp [m,n,d];omega]
  have test:=ban n start (V.take h) (V.drop h)
  dsimp only at test
  rw [List.take_append_drop,size,len,first,Bool.not_not] at test
  have fit_:h≤n:=by dsimp [n];omega
  have out:=test fit_ pal cb cc next_ tail_ after_ middle leftmat rightmat
  change traceTest (C.b*C.c) (W.a+W.d) (2+d) (!(s t))=false at out
  rwa [show 2+d=L by dsimp [d];omega] at out
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- ForbiddenChristoffelTrace
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap
noncomputable section
theorem end_digits {k L:ℤ} (kp:0 < k) (kl:k < L):
    Christoffel.digit k L 0=true ∧ Christoffel.digit k L (L-1)=false:=by
  have lp:0 < L:=kp.trans kl
  have tail:(L-1)*k/L < k:=(Int.ediv_lt_iff_lt_mul lp).mpr (by nlinarith only [kp])
  have full:L*k/L=k:=by rw [Int.mul_ediv_cancel_left _ lp.ne']
  simp [Christoffel.digit,Christoffel.count,Int.ediv_eq_zero_of_lt kp.le kl,full,tail.ne']
theorem word_from_forbidden_center {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m:ℤ)+v.n):
    let L:=v.m+v.n
    Christoffel.word (v.a+v.b) L=true::(FareyBracket.segment s (t+1) (L-2)++[false]):=by
  let L:=v.m+v.n
  let k:=v.a+v.b
  let V:=FareyBracket.segment s (t+1) (L-2)
  have lz:(L:ℤ)=(v.m:ℤ)+v.n:=by simp [L]
  have two:2≤L:=by dsimp [L];have:=v.mp;have:=v.np;omega
  have vn:V.length=L-2:=FareyBracket.segment_size _ _ _
  have ends:=end_digits kp (lz ▸ kl)
  let Q:=zeroPrefix s
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have inner (h:ℕ) (hp:0<h) (hl:h+1<L):s (t+h)=Christoffel.digit k L h:=by
    have step:=central_increments v irr z (short.proper t) bad hp hl
    have count_:=zero_delta s t h
    change P (h+1)-P h=_ at count_
    change P (h+1)-P h=Christoffel.count k L ((h:ℤ)+1)-Christoffel.count k L h at step
    unfold Christoffel.digit
    cases b:s (t+h) <;> simp [b] at count_ ⊢ <;> omega
  change word k L=true::(V++[false])
  apply List.ext_getElem
  · simp only [word,List.length_ofFn,List.length_cons,List.length_append,List.length_nil];omega
  · intro i li ri
    have lt_:i<L:=by simpa [word] using li
    rw [word_get]
    cases i with
    | zero=>exact ends.1
    | succ j=>
      rw [List.getElem_cons_succ]
      by_cases pre:j<V.length
      · rw [List.getElem_append_left pre]
        change Christoffel.digit k L (j+1:ℕ)=(FareyBracket.segment s (t+1) (L-2))[j]
        rw [FareyBracket.segment_digit]
        exact (show t+1+j=t+(j+1) by omega) ▸ (inner (j+1) (by omega) (by omega)).symm
      · have last:j=V.length:=by omega
        rw [List.getElem_append_right (by omega)]
        have zero:j-V.length=0:=by omega
        simp only [zero,List.getElem_cons_zero]
        have id:((j+1:ℕ):ℤ)=(L:ℤ)-1:=by omega
        rw [id]
        exact ends.2
theorem forbidden_word_trace {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m:ℤ)+v.n) (b:Bool):
    let V:=FareyBracket.segment s (t+1) (v.m+v.n-2)
    trN ((matrixWord V).merge (swapWord b))=(christoffelTrace (v.a+v.b) (v.m+v.n)).toNat:=by
  let V:=FareyBracket.segment s (t+1) (v.m+v.n-2)
  have eq:=word_from_forbidden_center v irr short bad kp kl
  have pal:V.reverse=V:=FareyBracket.central_palindrome short bad
  change word (v.a+v.b) (v.m+v.n)=[true]++(V++[false]) at eq
  change trN ((matrixWord V).merge (swapWord b))=_
  rw [trace_independent V pal b,christoffelTrace,eq,append_matrix,trace_conjugate,append_matrix,assoc_word]
  simp [matrixWord,unit_right,A,trace,trN]
  omega
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- InitialFareyCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem maximum_initial_forbidden_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃B:ℕ,∀p≥B,∀v∈initialForbidden,block (bit x) p v.1≠v.2:=by
  obtain ⟨T,short⟩:=max_forbidden hf c.unit c.fixed c.nd c.peak
  obtain ⟨M,motif⟩:=maximum_motifs hf c.unit c.fixed c.nd c.peak
  obtain ⟨N,mixed⟩:=c.six hf
  refine ⟨max T (max M N),?_⟩
  intro p late v mem
  obtain ⟨p1,p2,p3,p4⟩:=short p (by omega)
  obtain ⟨b1,b2⟩:=mixed_six_blocks (mixed p (by omega))
  simp only [initialForbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact motif _ (by omega) _ (by decide)
  · exact motif _ (by omega) _ (by decide)
  · exact motif _ (by omega) _ (by decide)
  · exact b1
  · exact b2
def firstBracket (α:ℝ) (lo:1/6 < α) (hi:α < 1/5):FareyBracket α where
  a:=1
  m:=5
  b:=1
  n:=6
  mp:=by decide
  np:=by decide
  det:=by decide
  up:=by norm_num;linarith
  up_lt:=by norm_num;linarith
  down:=by norm_num;linarith
  down_lt:=by norm_num;linarith
theorem initial_farey_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃T:ℕ,∀α:ℝ,Irrational α → 1/6 < α → α < 1/5 →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) 11:=by
  obtain ⟨B,all_⟩:=maximum_initial_forbidden_interior hf c
  refine ⟨B+6,?_⟩
  intro α irr lo hi
  let v:=firstBracket α lo hi
  apply extend_short_counts v irr (S:=6) (by change 5≤6;decide) (by change 6≤6;decide)
  intro p h hp lim
  let j:=B+p
  let w:Fin 4096:=⟨block (bit x) j 12,block_lt ..⟩
  have pass:initialPass w.val=true:=by
    apply List.all_eq_true.mpr
    intro kw mem
    apply List.all_eq_true.mpr
    intro i range
    have len:kw.1≤12:=by
      change kw∈initialForbidden at mem
      simp only [initialForbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have inside:i+kw.1≤12:=by have:=List.mem_range.mp range;omega
    have pos:j+i≥B:=by dsimp[j];omega
    change (part (block (bit x) j 12) 12 i kw.1 != kw.2)=true
    rw [block_part _ _ _ _ _ inside,bne_iff_ne]
    exact all_ _ pos _ mem
  obtain ⟨five,sixLo,sixHi⟩:=initial_table w pass
  have num (d:ℕ) (e:d≤6):
      (zeros d (part w.val 12 6 d):ℤ)=subcounts (zeroPrefix (fun j=>bit x (B+6+j))) p d:=by
    change (zeros d (part (block (bit x) j 12) 12 6 d):ℤ)=_
    rw [block_part _ _ _ _ _ (by omega),zeros_block,shifted_zero_counts]
    congr 1;dsimp[j];omega
  by_cases small:h<6
  · have fit:0 < (h:ℝ):=by exact_mod_cast hp
    have five':(h:ℝ)≤5:=by exact_mod_cast (show h≤5 by omega)
    have pos:0 < (h:ℝ)*α:=mul_pos fit (by linarith)
    have cap:(h:ℝ)*α<1:=by nlinarith only [mul_le_mul_of_nonneg_right five' (show 0≤α by linarith),hi]
    rw [Int.floor_eq_zero_iff.mpr ⟨pos.le,cap⟩,show ⌈(h:ℝ)*α⌉=1 from Int.ceil_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩,←num h (by omega)]
    exact ⟨by positivity,by exact_mod_cast five ⟨h,small⟩⟩
  · have hh:h=6:=by omega
    subst h
    have floor:⌊(6:ℝ)*α⌋=1:=Int.floor_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩
    have ceil:⌈(6:ℝ)*α⌉=2:=Int.ceil_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩
    norm_num only [Nat.cast_ofNat] at *
    rw [floor,ceil,←num 6 le_rfl]
    exact ⟨by exact_mod_cast sixLo,by exact_mod_cast sixHi⟩
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceSelectedIntervals
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set
structure TraceBracket where
  a:ℤ
  m:ℕ
  b:ℤ
  n:ℕ
namespace TraceBracket
def length (v:TraceBracket):ℕ:=v.m+v.n
def numerator (v:TraceBracket):ℤ:=v.a+v.b
def contracting (v:TraceBracket):Bool:=decide ((christoffelTrace v.numerator v.length).toNat^2 < 2^v.length)
def next (v:TraceBracket):TraceBracket:=
  if v.contracting then ⟨v.a,v.m,v.numerator,v.length⟩ else ⟨v.numerator,v.length,v.b,v.n⟩
def inside (v:TraceBracket) (α:ℝ):Prop:=(v.b:ℝ)<v.n*α ∧ (v.m:ℝ)*α<v.a
theorem next_refines {v:TraceBracket} (h:Refinement v.a v.m v.b v.n):
    Refinement v.next.a v.next.m v.next.b v.next.n:=by
  unfold next;split
  · exact Refinement.upper h
  · exact Refinement.lower h
theorem next_length {v:TraceBracket} (h:Refinement v.a v.m v.b v.n):v.length < v.next.length:=by
  have mp:=h.invariants.mp
  have np:=h.invariants.np
  unfold next;split <;>dsimp [length] <;>omega
theorem inside_parent {v:TraceBracket} {α:ℝ} (h:v.next.inside α):v.inside α ∧
    ((christoffelTrace v.numerator v.length).toNat^2 < 2^v.length ↔ (v.numerator:ℝ)<(v.length:ℝ)*α):=by
  by_cases yes:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
  · rw [next,if_pos (show v.contracting=true from decide_eq_true yes)] at h
    change ((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α ∧ (v.m:ℝ)*α < v.a at h
    simp only [yes, true_iff]
    dsimp [inside,numerator,length];push_cast
    obtain ⟨l,r⟩:=h
    push_cast at l
    exact ⟨⟨by nlinarith only [l,r],r⟩,l⟩
  · rw [next,if_neg (show ¬v.contracting=true by change ¬decide _=true;simpa only [decide_eq_true_eq] using yes)] at h
    change (v.b:ℝ) < v.n*α ∧ ((v.m+v.n:ℕ):ℝ)*α < ((v.a+v.b:ℤ):ℝ) at h
    simp only [yes,false_iff]
    dsimp [inside,numerator,length];push_cast
    obtain ⟨l,r⟩:=h
    push_cast at r
    refine ⟨⟨l,by nlinarith only [l,r]⟩,not_lt_of_ge r.le⟩
def stage : ℕ→TraceBracket
  | 0=>⟨1,5,1,6⟩
  | i+1=>(stage i).next
theorem stage_refines (i:ℕ):Refinement (stage i).a (stage i).m (stage i).b (stage i).n:=by
  induction i with
  | zero=>exact Refinement.initial
  | succ i ih=>exact next_refines ih
theorem stage_height (i:ℕ):11+i≤(stage i).length:=by
  induction i with
  | zero=>decide
  | succ i ih=>exact Nat.succ_le_of_lt (ih.trans_lt (next_length (stage_refines i)))
def bracket {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n) {α:ℝ} (inside_:v.inside α):FareyBracket α:=by
  have h:=ref.invariants
  have mp:1≤(v.m:ℝ):=by exact_mod_cast (show 1≤v.m by have:=h.mp;omega)
  have np:1≤(v.n:ℝ):=by exact_mod_cast (show 1≤v.n by have:=h.np;omega)
  have det:(v.a:ℝ)*v.n-(v.b:ℝ)*v.m=1:=by exact_mod_cast h.det
  have l:0<(v.a:ℝ)-v.m*α:=sub_pos.mpr inside_.2
  have r:0<(v.n:ℝ)*α-v.b:=sub_pos.mpr inside_.1
  have bound:(v.n:ℝ)*((v.a:ℝ)-v.m*α)+(v.m:ℝ)*((v.n:ℝ)*α-v.b)=1:=by linear_combination det
  have u:=mul_le_mul_of_nonneg_right np l.le
  have d:=mul_le_mul_of_nonneg_right mp r.le
  refine ⟨v.a,v.b,v.m,v.n,by have:=h.mp;omega,by have:=h.np;omega,h.det,l,?_,r,?_⟩
  · linarith only [bound,u,mul_pos (show 0<(v.m:ℝ) by linarith) r]
  · linarith only [bound,d,mul_pos (show 0<(v.n:ℝ) by linarith) l]
end TraceBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FareyLogCorrection
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.ReturnGap
noncomputable section
def perron (t:ℝ):ℝ:=(t+Real.sqrt (t^2-4))/2
theorem perron_trace {t:ℝ} (big:4≤t):3≤perron t ∧ t=perron t+1/perron t:=by
  have arg:0≤t^2-4:=by nlinarith only [sq_nonneg (t-4),big]
  have rt:=Real.sq_sqrt arg
  have nn:=Real.sqrt_nonneg (t^2-4)
  have rise:2≤Real.sqrt (t^2-4):=by nlinarith only [rt,nn,sq_nonneg (t-4),big]
  have large:3≤perron t:=by dsimp [perron];linarith only [big,rise]
  have pos:0<perron t:=by linarith
  refine ⟨large,?_⟩
  apply mul_right_cancel₀ pos.ne' (b:=perron t)
  rw [add_mul,one_div_mul_cancel pos.ne']
  dsimp [perron];nlinarith only [rt]
theorem trace_sheet_increasing {a b:ℝ} (ap:1≤a) (bp:1≤b) (le_:a≤b):a+1/a≤b+1/b:=by
  have ab:1≤a*b:=one_le_mul_of_one_le_of_one_le ap bp
  have factor:=mul_nonneg (sub_nonneg.mpr le_) (sub_nonneg.mpr ab)
  have pos:0<a*b:=by linarith
  apply (mul_le_mul_iff_left₀ pos).mp
  have an:a≠0:=by linarith
  have bn:b≠0:=by linarith
  field_simp [an,bn] at *
  nlinarith only [factor]
theorem mixed_log_correction {A B E:ℝ} (a:3≤A) (b:3≤B) (e:3≤E)
    (large:max A B≤E+1/E) (fr:(A+1/A)^2+(B+1/B)^2+(E+1/E)^2-(A+1/A)*(B+1/B)*(E+1/E)=5):
    A*B<E ∧ 0<Real.log (E/(A*B)) ∧ Real.log (E/(A*B))<3/(A*B)^2:=by
  let K:=A*B
  have kp:0<K:=mul_pos (by linarith) (by linarith)
  have k1:1≤K:=one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have ep:0<E:=by linarith
  obtain ⟨hp,id⟩:=fricke_twist a b large fr
  obtain ⟨_,_,cap⟩:=four_rates a b hp id
  change (K+1/K+(E+1/E-K-1/K))^2<K^2+8 at cap
  rw [show K+1/K+(E+1/E-K-1/K)=E+1/E by ring] at cap
  have ke:K<E:=by
    by_contra! rev
    have order:=trace_sheet_increasing (by linarith : 1≤E) k1 rev
    change 0<E+1/E-K-1/K at hp
    linarith only [order,hp]
  have ed:E*(1/E)=1:=by field_simp
  have sq:E^2<K^2+6:=by nlinarith only [cap,ed,sq_nonneg (1/E)]
  have qp:0<E/K:=div_pos ep kp
  have logineq:=Real.log_le_sub_one_of_pos (pow_pos qp 2)
  rw [Real.log_pow,div_pow] at logineq
  have ub:E^2/K^2<1+6/K^2:=by
    calc E^2/K^2 < (K^2+6)/K^2:=(div_lt_div_iff_of_pos_right (pow_pos kp 2)).mpr sq
         _ = 1+6/K^2:=by rw [add_div,div_self (pow_ne_zero 2 kp.ne')]
  change A*B<E ∧ 0<Real.log (E/K) ∧ Real.log (E/K)<3/K^2
  refine ⟨ke,Real.log_pos ((one_lt_div kp).mpr ke),?_⟩
  norm_num only [Nat.cast_ofNat] at logineq
  rw [show 6/K^2=2*(3/K^2) by ring] at ub
  linarith only [logineq,ub]
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceStageEnergies
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket MinkowskiSeparation.ReturnGap
noncomputable section
def wordRoot (a:ℤ) (m:ℕ):ℝ:=perron (christoffelTrace a m)
def energy (a:ℤ) (m:ℕ):ℝ:=(wordRoot a m)^2/(2:ℝ)^m
theorem stage_product_growth {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    let A:=wordRoot v.a v.m;let B:=wordRoot v.b v.n;let E:=wordRoot v.numerator v.length
    A*B<E ∧ 0<Real.log (E/(A*B)) ∧ Real.log (E/(A*B))<3/(A*B)^2:=by
  intro A B E
  have law:=ref.invariants
  let X:ℝ:=christoffelTrace v.a v.m
  let Y:ℝ:=christoffelTrace v.b v.n
  let Z:ℝ:=christoffelTrace v.numerator v.length
  have xx:4≤X:=by dsimp only [X];exact_mod_cast law.x4
  have yy:4≤Y:=by dsimp only [Y];exact_mod_cast law.y4
  have gx:X≤Z:=by dsimp only [X,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast (max_le_iff.mp law.zmax).1
  have gy:Y≤Z:=by dsimp only [Y,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast (max_le_iff.mp law.zmax).2
  have zz:=xx.trans gx
  obtain ⟨a,ax⟩:=perron_trace xx
  obtain ⟨b,by_⟩:=perron_trace yy
  obtain ⟨e,ez⟩:=perron_trace zz
  change X=A+1/A at ax;change Y=B+1/B at by_;change Z=E+1/E at ez
  have fr:X^2+Y^2+Z^2-X*Y*Z=5:=by
    have h:=law.fricke
    unfold FrickeFive at h
    dsimp only [X,Y,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast h
  have pp:0<A:=by change 3≤A at a;linarith
  have qq:0<B:=by change 3≤B at b;linarith
  have mx:max A B≤Z:=max_le (by linarith only [ax,gx,one_div_pos.mpr pp]) (by linarith only [by_,gy,one_div_pos.mpr qq])
  rw [ax,by_,ez] at fr
  exact mixed_log_correction a b e (ez ▸ mx) fr
theorem next_energy_sign {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    if v.contracting then energy v.numerator v.length<1 else 1<energy v.numerator v.length:=by
  have h:=ref.invariants
  let Z:=christoffelTrace v.numerator v.length
  let τ:=Z.toNat
  let E:=wordRoot v.numerator v.length
  have z4:4≤Z:=h.x4.trans ((max_le_iff.mp h.zmax).1)
  have cast_:(τ:ℤ)=Z:=Int.toNat_of_nonneg (by omega)
  have eq:(τ:ℝ)=(Z:ℝ):=by exact_mod_cast cast_
  have zreal:4≤(Z:ℝ):=by exact_mod_cast z4
  obtain ⟨e,ez⟩:=perron_trace zreal
  change (Z:ℝ)=E+1/E at ez
  change 3≤E at e
  have pos:0<E:=by linarith only [e]
  have inv:1/E≤1:=(div_le_one pos).mpr (by linarith)
  have epow:E*(1/E)=1:=by field_simp
  have lim:(τ:ℝ)^2≤E^2+3:=by
    rw [eq,ez];nlinarith only [epow,pow_le_pow_left₀ (one_div_pos.mpr pos).le inv 2]
  have strict:E^2<(τ:ℝ)^2:=by
    rw [eq,ez];nlinarith only [epow,sq_nonneg (1/E)]
  have large:6≤v.length:=by dsimp [TraceBracket.length];have:=h.mp;have:=h.np;omega
  have parity:τ%2=1-v.length%2:=by
    have q:=h.zp
    change Z%2=1-((v.m:ℤ)+v.n)%2 at q
    have len:((v.length:ℕ):ℤ)=(v.m:ℤ)+v.n:=by simp [TraceBracket.length]
    rw [←len,←cast_] at q;omega
  rcases trace_gap τ v.length large parity with low|high
  · have cut:v.contracting=true:=decide_eq_true low
    rw [if_pos cut];apply (div_lt_one (by positivity : 0<(2:ℝ)^v.length)).mpr
    exact strict.trans (by exact_mod_cast low)
  · have cut:¬v.contracting=true:=by change ¬decide (τ^2<2^v.length)=true;simp;omega
    rw [if_neg cut];apply (one_lt_div (by positivity : 0<(2:ℝ)^v.length)).mpr
    have up:(2:ℝ)^v.length+8≤(τ:ℝ)^2:=by exact_mod_cast high
    linarith only [lim,up]
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceEnergyBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
theorem initial_energy:1<energy 1 5 ∧ 1/2<energy 1 6 ∧ energy 1 6<1:=by
  obtain ⟨h6,h7,_⟩:=Christoffel.initial_traces
  change christoffelTrace 1 5=6 at h6
  change christoffelTrace 1 6=7 at h7
  unfold energy wordRoot perron;rw [h6,h7];norm_num
  all_goals have u:=Real.sq_sqrt (by norm_num : (0:ℝ)≤32)
  all_goals have v:=Real.sq_sqrt (by norm_num : (0:ℝ)≤45)
  all_goals have up:=Real.sqrt_nonneg (32:ℝ)
  all_goals have vp:=Real.sqrt_nonneg (45:ℝ)
  have r:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤25) (by norm_num : (25:ℝ)<32)
  norm_num at r
  refine ⟨?_,?_,?_⟩
  · apply (lt_div_iff₀ (by norm_num : 0<(32:ℝ))).mpr
    linear_combination (norm := ring_nf) (1/4)*u+3*r <;> linarith only [u]
  · nlinarith only [v,vp]
  · have s:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤45) (by norm_num : (45:ℝ)<49)
    norm_num at s
    nlinarith only [v,s]
theorem energy_growth {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    energy v.a v.m*energy v.b v.n<energy v.numerator v.length:=by
  have eq:=stage_product_growth ref
  have p:0≤wordRoot v.a v.m:=by
    have hx:(4:ℝ)≤(christoffelTrace v.a v.m:ℝ):=by exact_mod_cast ref.invariants.x4
    exact (by linarith only [(perron_trace hx).1] : 0≤perron (christoffelTrace v.a v.m))
  have q:0≤wordRoot v.b v.n:=by
    have hy:(4:ℝ)≤(christoffelTrace v.b v.n:ℝ):=by exact_mod_cast ref.invariants.y4
    exact (by linarith only [(perron_trace hy).1] : 0≤perron (christoffelTrace v.b v.n))
  have strict:=pow_lt_pow_left₀ eq.1 (mul_nonneg p q) (by decide : (2:ℕ)≠0)
  unfold energy
  rw [div_mul_div_comm,←mul_pow,TraceBracket.length,pow_add]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr strict
theorem selected_energies (i:ℕ):
    let v:=stage i
    1<energy v.a v.m ∧ 1/2<energy v.b v.n ∧ energy v.b v.n<1:=by
  induction i with
  | zero=>exact initial_energy
  | succ i ih=>
    let v:=stage i
    change 1<energy v.a v.m ∧ 1/2<energy v.b v.n ∧ energy v.b v.n<1 at ih
    change 1<energy v.next.a v.next.m ∧ 1/2<energy v.next.b v.next.n ∧ energy v.next.b v.next.n<1
    have s:=next_energy_sign (stage_refines i)
    have grow:=energy_growth (stage_refines i)
    change (if v.contracting then energy v.numerator v.length<1 else 1<energy v.numerator v.length) at s
    by_cases h:v.contracting=true
    · rw [if_pos h] at s
      simp only [next,h,if_true]
      have pos:0<energy v.b v.n:=by linarith only [ih.2.1]
      have inc:=mul_lt_mul_of_pos_right ih.1 pos
      change energy v.a v.m*energy v.b v.n<energy v.numerator v.length at grow
      exact ⟨ih.1,by linarith only [ih.2.1,inc,grow],s⟩
    · rw [if_neg h] at s
      simp only [next,h]
      exact ⟨s,ih.2⟩
def correction (v:TraceBracket):ℝ:=Real.log (wordRoot v.numerator v.length/(wordRoot v.a v.m*wordRoot v.b v.n))
theorem small_correction (i:ℕ):
    0<correction (stage i) ∧ correction (stage i)<6/(2:ℝ)^(stage i).length:=by
  let v:=stage i
  obtain ⟨_,pos,up⟩:=stage_product_growth (stage_refines i)
  obtain ⟨a,b,_⟩:=selected_energies i
  change 1<energy v.a v.m at a
  change 1/2<energy v.b v.n at b
  have prod:1/2<energy v.a v.m*energy v.b v.n:=by
    have k:=mul_lt_mul_of_pos_right a (by linarith only [b] : 0<energy v.b v.n)
    linarith only [b,k]
  unfold energy at prod;rw [div_mul_div_comm,←mul_pow,←pow_add] at prod
  let K:=wordRoot v.a v.m*wordRoot v.b v.n
  change 1/2<K^2/(2:ℝ)^v.length at prod
  have powpos:0<(2:ℝ)^v.length:=by positivity
  have lb:=(lt_div_iff₀ powpos).mp prod
  have kp:0<K^2:=by linarith only [lb,powpos]
  refine ⟨pos,lt_trans up ?_⟩
  change 3/K^2<6/(2:ℝ)^v.length
  apply (div_lt_div_iff₀ kp powpos).mpr
  linarith only [lb]
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceLogDeterminant
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def rate (a:ℤ) (m:ℕ):ℝ:=Real.log (energy a m)/2
def logDet (v:TraceBracket):ℝ:=(v.n:ℝ)*rate v.a v.m-(v.m:ℝ)*rate v.b v.n
theorem rate_identity {a:ℤ} {m:ℕ} (h:4≤christoffelTrace a m):
    rate a m=Real.log (wordRoot a m)-(m:ℝ)*Real.log 2/2:=by
  have h':(4:ℝ)≤(christoffelTrace a m:ℝ):=by exact_mod_cast h
  have pos:0<wordRoot a m:=by dsimp [wordRoot];linarith only [(perron_trace h').1]
  unfold rate energy
  rw [Real.log_div (pow_ne_zero 2 pos.ne') (by positivity),Real.log_pow,Real.log_pow]
  push_cast;ring
theorem mediant_rate {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v:=by
  let h:=ref.invariants
  have z:4≤christoffelTrace v.numerator v.length:=h.x4.trans ((max_le_iff.mp h.zmax).1)
  have p {a:ℤ} {m:ℕ} (big:4≤christoffelTrace a m):0<wordRoot a m:=by
    have u:(4:ℝ)≤(christoffelTrace a m:ℝ):=by exact_mod_cast big
    dsimp [wordRoot];linarith only [(perron_trace u).1]
  unfold correction
  rw [rate_identity z,rate_identity h.x4,rate_identity h.y4,Real.log_div (p z).ne' (mul_pos (p h.x4) (p h.y4)).ne',Real.log_mul (p h.x4).ne' (p h.y4).ne']
  simp only [TraceBracket.length,Nat.cast_add];ring
theorem selected_rate_signs (i:ℕ):
    0<rate (stage i).a (stage i).m ∧ rate (stage i).b (stage i).n<0:=by
  obtain ⟨a,b,c⟩:=selected_energies i
  exact ⟨div_pos (Real.log_pos a) (by norm_num),div_neg_of_neg_of_pos (Real.log_neg (by linarith only [b]) c) (by norm_num)⟩
theorem initial_determinant:5/16<logDet (stage 0):=by
  have ⟨r,_,_⟩:=initial_energy
  have pos:0<rate 1 5:=div_pos (Real.log_pos r) (by norm_num)
  have hx:christoffelTrace 1 6=7:=Christoffel.initial_traces.2.1
  have cap:energy 1 6<7/8:=by
    unfold energy wordRoot perron;rw [hx];norm_num
    have s:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤45) (by norm_num : (45:ℝ)<49)
    norm_num at s
    nlinarith only [s,Real.sq_sqrt (by norm_num : (0:ℝ)≤45)]
  have v:=initial_energy.2.1
  have up:=Real.log_le_sub_one_of_pos (by linarith only [v] : 0<energy 1 6)
  change 5/16<(6:ℝ)*rate 1 5-5*(Real.log (energy 1 6)/2)
  linarith only [pos,up,cap]
theorem determinant_step (i:ℕ):
    let v:=stage i
    |logDet v.next-logDet v|≤(v.length:ℝ)*correction v:=by
  let v:=stage i
  have add_:=mediant_rate (stage_refines i)
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at add_
  have pos:0≤correction v:=(small_correction i).1.le
  have m:(v.m:ℝ)≤v.length:=by exact_mod_cast (Nat.le_add_right v.m v.n)
  have n:(v.n:ℝ)≤v.length:=by exact_mod_cast (Nat.le_add_left v.n v.m)
  change |logDet v.next-logDet v|≤(v.length:ℝ)*correction v
  by_cases h:v.contracting=true
  · have id:logDet v.next-logDet v= -((v.m:ℝ)*correction v):=by
      simp only [next,h,if_true,logDet];rw [add_];simp only [TraceBracket.length,Nat.cast_add];ring
    rw [id,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos)]
    exact mul_le_mul_of_nonneg_right m pos
  · have id:logDet v.next-logDet v=(v.n:ℝ)*correction v:=by
      simp only [next,h,Bool.false_eq_true,if_false,logDet];rw [add_];simp only [TraceBracket.length,Nat.cast_add];ring
    rw [id,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos)]
    exact mul_le_mul_of_nonneg_right n pos
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceDriftBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def remainingDrift (L:ℕ):ℝ:=12*((L:ℝ)+1)/(2:ℝ)^L
theorem drift_difference (L:ℕ):
    remainingDrift L-remainingDrift (L+1)=6*(L:ℝ)/(2:ℝ)^L:=by
  unfold remainingDrift;rw [pow_succ,Nat.cast_add_one];ring
theorem drift_antitone:Antitone remainingDrift:=by
  apply antitone_nat_of_succ_le
  intro L
  have h:=drift_difference L
  have k:0≤6*(L:ℝ)/(2:ℝ)^L:=by positivity
  linarith
theorem determinant_tail_bound (i:ℕ):
    |logDet (stage i)-logDet (stage 0)|≤remainingDrift 11-remainingDrift (stage i).length:=by
  induction i with
  | zero=>change |logDet (stage 0)-logDet (stage 0)|≤remainingDrift 11-remainingDrift 11;simp
  | succ i ih=>
    let v:=stage i
    have tr:|logDet v.next-logDet (stage 0)|≤|logDet v.next-logDet v|+|logDet v-logDet (stage 0)|:=
      abs_sub_le _ _ _
    have side:=determinant_step i
    change |logDet v.next-logDet v|≤(v.length:ℝ)*correction v at side
    have cap:=mul_le_mul_of_nonneg_left (small_correction i).2.le (Nat.cast_nonneg v.length (α:=ℝ))
    change (v.length:ℝ)*correction v≤(v.length:ℝ)*(6/(2:ℝ)^v.length) at cap
    rw [show (v.length:ℝ)*(6/(2:ℝ)^v.length)=6*(v.length:ℝ)/(2:ℝ)^v.length by ring,←drift_difference] at cap
    have le_:remainingDrift v.next.length≤remainingDrift (v.length+1):=drift_antitone (next_length (stage_refines i))
    change |logDet v-logDet (stage 0)|≤remainingDrift 11-remainingDrift v.length at ih
    change |logDet v.next-logDet (stage 0)|≤remainingDrift 11-remainingDrift v.next.length
    linarith only [tr,side,cap,le_,ih]
theorem determinant_bounds (i:ℕ):
    1/5<logDet (stage i) ∧ logDet (stage i)≤logDet (stage 0)+9/128:=by
  have b:=determinant_tail_bound i
  have num:remainingDrift 11=9/128:=by norm_num [remainingDrift]
  have nonneg:0≤remainingDrift (stage i).length:=by unfold remainingDrift;positivity
  rw [abs_le,num] at b
  constructor <;> linarith only [b.1,b.2,nonneg,initial_determinant]
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceRateGap
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket MinkowskiSeparation.ReturnGap
noncomputable section
theorem integer_rate_gap {t L:ℕ} (big:5 ≤ L) (parity:t%2=1-L%2):
    t^2 < 2^L ∨ 2^L+4 ≤ t^2:=by
  by_cases eq:L=5
  · subst L
    by_cases s:t ≤ 5
    · left
      have le_:=Nat.pow_le_pow_left s 2
      omega
    · right
      have le_:=Nat.pow_le_pow_left (by omega : 6 ≤ t) 2
      omega
  · rcases trace_gap t L (by omega) parity with low|high
    · exact Or.inl low
    · exact Or.inr (by omega)
theorem relative_log_gap {U R:ℝ} (up:1 ≤ U) (rp:0 < R) (gap:R*U+1 ≤ U ∨ U+1 ≤ R*U):
    1/(4*U)  ≤  |Real.log R/2|:=by
  have pos:0 < U:=by linarith
  rcases gap with below|above
  · have hl:=Real.log_le_sub_one_of_pos rp
    have lock:R  ≤  1-1/U:=by
      have h:1/U  ≤  1-R:=(div_le_iff₀ pos).mpr (by nlinarith only [below])
      linarith only [h]
    have q:1/(4*U)  ≤  -(Real.log R/2):=by
      rw [show 1/(4*U)=(1/U)/4 by ring]
      linarith only [hl,lock,one_div_pos.mpr pos]
    exact q.trans (neg_le_abs _)
  · have inv:R⁻¹  ≤  U/(U+1):=by
      rw [←one_div,div_le_div_iff₀ rp (by linarith)]
      linarith only [above]
    have log:=Real.log_le_sub_one_of_pos (inv_pos.mpr rp)
    rw [Real.log_inv] at log
    have id:U/(U+1)=1-1/(U+1):=by field_simp [show U+1≠0 by linarith];ring
    rw [id] at inv
    have half:1/(2*U) ≤ 1/(U+1):=one_div_le_one_div_of_le (by linarith) (by linarith)
    have q:1/(4*U)  ≤  Real.log R/2:=by
      rw [show 1/(4*U)=(1/(2*U))/2 by ring]
      linarith only [half,log,inv]
    exact q.trans (le_abs_self _)
theorem word_rate_gap {a:ℤ} {m:ℕ} (big:5 ≤ m) (gt:4 ≤ christoffelTrace a m)
    (par:christoffelTrace a m%2=1-(m:ℤ)%2):
    1/(4*(2:ℝ)^m)  ≤  |rate a m|:=by
  let Z:=christoffelTrace a m
  let t:=Z.toNat
  let E:=wordRoot a m
  have ge_:4 ≤ Z:=gt
  have ci:(t:ℤ)=Z:=Int.toNat_of_nonneg (by omega)
  have cr:(t:ℝ)=(Z:ℝ):=by exact_mod_cast ci
  have z4:(4:ℝ) ≤ Z:=by exact_mod_cast ge_
  obtain ⟨ep,tr⟩:=perron_trace z4
  change 3 ≤ E at ep
  change (Z:ℝ)=E+1/E at tr
  have p:0 < E:=by linarith
  have inv:1/E ≤ 1:=(div_le_one p).mpr (by linarith)
  have eq:E*(1/E)=1:=by field_simp
  have lim:(t:ℝ)^2 ≤ E^2+3:=by rw [cr,tr];nlinarith only [eq,pow_le_pow_left₀ (one_div_pos.mpr p).le inv 2]
  have low:E^2+1 ≤ (t:ℝ)^2:=by rw [cr,tr];nlinarith only [eq,sq_nonneg (1/E)]
  have parity:t%2=1-m%2:=by change Z%2=1-(m:ℤ)%2 at par;rw [←ci] at par;omega
  let U:ℝ:=2^m
  have up:1 ≤ U:=one_le_pow₀ (by norm_num)
  have pos:0 < U:=by linarith
  apply relative_log_gap up (div_pos (pow_pos p 2) pos)
  change E^2/U*U+1 ≤ U ∨ U+1 ≤ E^2/U*U
  rw [div_mul_cancel₀ _ pos.ne']
  rcases integer_rate_gap big parity with small|large
  · left
    have z:(t:ℝ)^2 < (2:ℝ)^m:=by exact_mod_cast small
    exact low.trans z.le
  · right
    have z:(2:ℝ)^m+4 ≤ (t:ℝ)^2:=by exact_mod_cast large
    change (2:ℝ)^m+1 ≤ E^2
    linarith only [z,lim]
theorem parent_rate_gaps (i:ℕ):
    let v:=stage i
    1/(4*(2:ℝ)^v.m)  ≤  rate v.a v.m ∧ 1/(4*(2:ℝ)^v.n)  ≤  -rate v.b v.n:=by
  let h:=(stage_refines i).invariants
  obtain ⟨p,n⟩:=selected_rate_signs i
  have a:=word_rate_gap h.mp h.x4 h.xp
  have b:=word_rate_gap h.np h.y4 h.yp
  rw [abs_of_pos p] at a;rw [abs_of_neg n] at b;exact ⟨a,b⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceRunDrift
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def upperMagnitude (v:TraceBracket):ℝ:=rate v.a v.m
def lowerMagnitude (v:TraceBracket):ℝ:= -rate v.b v.n
theorem correction_relative (i:ℕ):
    let v:=stage i
    correction v < (3/4)*upperMagnitude v ∧ correction v < (3/4)*lowerMagnitude v:=by
  let v:=stage i
  obtain ⟨a,b⟩:=parent_rate_gaps i
  have gap:= (small_correction i).2
  have h:=(stage_refines i).invariants
  have m:32≤(2:ℝ)^v.m:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) h.mp)
  have n:32≤(2:ℝ)^v.n:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) h.np)
  change correction v < 6/(2:ℝ)^(v.m+v.n) at gap
  rw [pow_add] at gap
  have compare (u w:ℝ) (up:0<u) (wp:32≤w):6/(u*w)≤(3/4)*(1/(4*u)):=by
    rw [show (3/4:ℝ)*(1/(4*u))=3/(16*u) by ring]
    apply (div_le_div_iff₀ (mul_pos up (by linarith)) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr wp) up.le]
  have ma:=compare ((2:ℝ)^v.m) ((2:ℝ)^v.n) (by positivity) n
  have mb:=compare ((2:ℝ)^v.n) ((2:ℝ)^v.m) (by positivity) m
  rw [mul_comm ((2:ℝ)^v.n)] at mb
  exact ⟨(gap.trans_le ma).trans_le (mul_le_mul_of_nonneg_left a (by norm_num)),
    (gap.trans_le mb).trans_le (mul_le_mul_of_nonneg_left b (by norm_num))⟩
theorem step_magnitude (i:ℕ):
    let v:=stage i
    if v.contracting then
      upperMagnitude v.next=upperMagnitude v ∧
      upperMagnitude v < lowerMagnitude v-lowerMagnitude v.next ∧
      lowerMagnitude v-lowerMagnitude v.next < (7/4)*upperMagnitude v
    else
      lowerMagnitude v.next=lowerMagnitude v ∧
      lowerMagnitude v/4 < upperMagnitude v-upperMagnitude v.next ∧
      upperMagnitude v-upperMagnitude v.next < lowerMagnitude v:=by
  let v:=stage i
  have add_:=mediant_rate (stage_refines i)
  have pos:0<correction v:=(small_correction i).1
  obtain ⟨a,b⟩:=correction_relative i
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at add_
  change correction v<(3/4)*rate v.a v.m at a
  change correction v<(3/4)*(-rate v.b v.n) at b
  dsimp only
  by_cases yes:v.contracting=true
  · change (stage i).contracting=true at yes
    simp only [yes,if_true,upperMagnitude,lowerMagnitude,next]
    dsimp [v] at add_ pos a b
    exact ⟨trivial,by linarith only [add_,pos],by linarith only [add_,a]⟩
  · change ¬(stage i).contracting=true at yes
    simp only [yes,Bool.false_eq_true,if_false,upperMagnitude,lowerMagnitude,next]
    dsimp [v] at add_ pos a b
    exact ⟨trivial,by linarith only [add_,b],by linarith only [add_,pos]⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceTestFromLogGap
namespace MinkowskiSeparation.Swaps.Distortion
noncomputable section
theorem traceTest_from_margin {A t L:ℕ} (ap:0<A) (large:4≤L) {E:ℝ} (ep:1<E)
    (eig:E^2+1=(t:ℝ)*E) (up:Bool)
    (margin:let f:ℝ:=(1+1/(A:ℝ))^4
            if up then f*2^L<E^2 else f*E^2<2^L):
    traceTest A t L up=true:=by
  have pos:0<(A:ℝ):=by exact_mod_cast ap
  have add:0<(A:ℝ)+1:=by positivity
  have ratio:(1+1/(A:ℝ))^4=((A:ℝ)+1)^4/(A:ℝ)^4:=by rw [←div_pow];congr 1;field_simp
  have a0:0<A^4:=pow_pos ap _
  cases up
  · have step:A+1≤2*A:=by omega
    have b:=Nat.pow_le_pow_left step 4
    rw [mul_pow] at b
    have four:2^4≤2^L:=Nat.pow_le_pow_right (by decide) large
    have fit:(A+1)^4≤2^L*A^4:=b.trans (Nat.mul_le_mul_right _ four)
    simp only [traceTest,Bool.false_eq_true,if_false,decide_eq_true_eq]
    refine ⟨fit,(rational_trace_test (by positivity) fit ep eig).2.mpr ?_⟩
    simp only [Bool.false_eq_true,if_false,ratio,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos pos 4)] at margin
    push_cast
    apply (lt_div_iff₀ (pow_pos add 4)).mpr
    linarith only [margin]
  · have fit:A^4≤2^L*(A+1)^4:=(Nat.pow_le_pow_left (by omega : A≤A+1) 4).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [traceTest,if_true,decide_eq_true_eq]
    refine ⟨fit,(rational_trace_test (by positivity) fit ep eig).1.mpr ?_⟩
    simp only [if_true,ratio] at margin
    push_cast
    convert margin using 1 <;> ring
theorem traceTest_from_log_gap {A t L:ℕ} (ap:0<A) (large:4≤L) {E:ℝ} (ep:1<E)
    (eig:E^2+1=(t:ℝ)*E) (up:Bool)
    (gap:let r:=Real.log (E^2/(2:ℝ)^L)/2
         if up then 2/(A:ℝ)<r else 2/(A:ℝ)< -r):
    traceTest A t L up=true:=by
  let U:ℝ:=2^L
  let F:ℝ:=(1+1/(A:ℝ))^4
  have pos:0<(A:ℝ):=by exact_mod_cast ap
  have ep':0<E:=by linarith
  have upos:0<U:=by positivity
  have fp:0<1+1/(A:ℝ):=by positivity
  have logF:Real.log F≤4/(A:ℝ):=by
    dsimp [F];rw [Real.log_pow]
    have h:=Real.log_le_sub_one_of_pos fp
    norm_num only [Nat.cast_ofNat]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have lf:0<F:=pow_pos fp _
  apply traceTest_from_margin ap large ep eig up
  change (if up then F*U<E^2 else F*E^2<U)
  change (if up then 2/(A:ℝ)<Real.log (E^2/U)/2 else 2/(A:ℝ)< -(Real.log (E^2/U)/2)) at gap
  rw [Real.log_div (pow_ne_zero 2 ep'.ne') upos.ne'] at gap
  rw [div_eq_mul_inv (2:ℝ) (A:ℝ)] at gap
  rw [div_eq_mul_inv (4:ℝ) (A:ℝ)] at logF
  cases up
  · simp only [Bool.false_eq_true,if_false] at gap ⊢
    apply (Real.log_lt_log_iff (mul_pos lf (pow_pos ep' 2)) upos).mp
    rw [Real.log_mul lf.ne' (pow_ne_zero 2 ep'.ne')];linarith only [gap,logF]
  · simp only [if_true] at gap ⊢
    apply (Real.log_lt_log_iff (mul_pos lf upos) (pow_pos ep' 2)).mp
    rw [Real.log_mul lf.ne' upos.ne'];linarith only [gap,logF]
end
end MinkowskiSeparation.Swaps.Distortion
end

section
-- FastRecordObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap Set OMA.S_oeis_a048820
open scoped Classical
noncomputable section
theorem fast_window_legal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀(T t j:ℕ) {α:ℝ} (v:FareyBracket α) (_:Refinement v.a v.m v.b v.n),Irrational α →
      1≤6*α → 6*α≤5 →
      let s:=fun i=>bit x (T+i)
      let L:=v.m+v.n
      let k:=v.a+v.b
      let h:=6*(j+1)
      shortCounts α (zeroPrefix s) L → h+1 < v.contextSpan → h+1≤t → N≤T+t-1 →
      (if v.upperFailure then 2/(4:ℝ)^j < rate k L else 2/(4:ℝ)^j < -rate k L) →
      mechanicalPrefix α (subcounts (zeroPrefix s) t) L:=by
  classical
  obtain ⟨N,ban⟩:=actual_forbidden_swap hf c
  refine ⟨N,?_⟩
  intro T t j α v ref irr low high s L k h legal fit late start gap
  by_contra bad
  let V:=FareyBracket.segment s (t+1) (L-2)
  let C:=matrixWord (V.take h)
  let A:=C.b*C.c
  let E:=wordRoot k L
  obtain ⟨len,_,right_⟩:=v.matching_exteriors irr legal bad fit late
  change (V.take h).length=h at len
  have mat:=reads_matrix right_
  change digitsMatrix s (t+L+1) (V.take h).length=C at mat
  rw [len] at mat
  let law:=ref.invariants
  have big:6<L:=by dsimp [L];have:=law.mp;have:=law.np;omega
  have floor_:=balanced_context_floor big low high legal (t+L+1) h j le_rfl
  rw [mat] at floor_
  have pos:0<2^j:=(by positivity)
  have b:=floor_.2.1
  have c_:=floor_.2.2.1
  have bound:4^j≤A:=by
    change 4^j≤C.b*C.c
    rw [show 4^j=(2^j)*(2^j) by rw [←mul_pow];rfl]
    exact Nat.mul_le_mul b c_
  have ap:0<A:=(by positivity : 0<4^j).trans_le bound
  have compare:2/(A:ℝ)≤2/(4:ℝ)^j:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast bound)
  have test:=ban T t h v irr legal bad fit late start (pos.trans_le b) (pos.trans_le c_)
  let Z:=christoffelTrace k L
  have canon:=forbidden_word_trace v irr legal bad (by have:=law.anum;have:=law.bnum;omega)
    (by have:=law.aban;have:=law.bban;omega) (s t)
  change trN ((matrixWord V).merge (swapWord (s t)))=Z.toNat at canon
  change traceTest A (trN ((matrixWord V).merge (swapWord (s t)))) L (!(s t))=false at test
  rw [canon] at test
  have z4:4≤Z:=law.x4.trans ((max_le_iff.mp law.zmax).1)
  have z4':(4:ℝ)≤Z:=by exact_mod_cast z4
  obtain ⟨e,tr⟩:=perron_trace z4'
  change 3≤E at e
  change (Z:ℝ)=E+1/E at tr
  have eq:(Z.toNat:ℝ)=(Z:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (show 0≤Z by omega))
  have eig:E^2+1=(Z.toNat:ℝ)*E:=by
    rw [eq,tr];field_simp [show E≠0 by linarith]
  have first:=(v.forbidden_boundary_digits irr legal bad (by omega : 1<v.contextSpan) (by omega)).1
  have yes:traceTest A Z.toNat L (!(s t))=true:=by
    apply traceTest_from_log_gap ap (by omega) (show 1<E by linarith) eig
    change (if !(s t) then 2/(A:ℝ)<rate k L else 2/(A:ℝ)< -rate k L)
    rw [first]
    by_cases side:v.upperFailure <;> simp [side] at gap ⊢ <;> exact compare.trans_lt gap
  rw [yes] at test
  contradiction
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceStageSwitches
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Filter
noncomputable section
theorem determinant_controls_rates (j:ℕ):
    let v:=stage j
    (v.n:ℝ)*rate v.a v.m≤logDet (stage 0)+9/128 ∧
    (v.m:ℝ)*(-rate v.b v.n)≤logDet (stage 0)+9/128:=by
  let v:=stage j
  obtain ⟨p,n⟩:=selected_rate_signs j
  have np:=mul_nonneg (Nat.cast_nonneg (stage j).n (α:=ℝ)) p.le
  have mp:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (stage j).m (α:=ℝ)) n.le
  have bound:=(determinant_bounds j).2
  change ((stage j).n:ℝ)*rate (stage j).a (stage j).m-((stage j).m:ℝ)*rate (stage j).b (stage j).n≤logDet (stage 0)+9/128 at bound
  constructor <;> linarith only [np,mp,bound]
theorem later_trace_choices (i:ℕ):
    (∃j ≥ i, (stage j).contracting=true) ∧ (∃j ≥ i, (stage j).contracting=false):=by
  let v:=stage i
  let D:=logDet (stage 0)+9/128
  obtain ⟨pp,nn⟩:=selected_rate_signs i
  change 0<rate v.a v.m at pp
  change rate v.b v.n<0 at nn
  constructor
  · by_contra! absent
    have stay (k:ℕ):(stage (i+k)).b=v.b ∧ (stage (i+k)).n=v.n:=by
      induction k with
      | zero=>exact ⟨rfl,rfl⟩
      | succ k ih=>
        have h:=absent (i+k) (by omega)
        change ((stage (i+k)).next.b=v.b ∧ (stage (i+k)).next.n=v.n)
        simpa [next,h] using ih
    let R:= -rate v.b v.n
    have rp:0<R:=neg_pos.mpr nn
    obtain ⟨k,large⟩:=exists_nat_gt (D/R+(v.n:ℝ))
    have hi:=stage_height (i+k)
    have hn:=(stay k).2
    change 11+(i+k)≤(stage (i+k)).m+(stage (i+k)).n at hi
    have le_:(k:ℝ)≤(stage (i+k)).m+(v.n:ℝ):=by exact_mod_cast (by omega : k≤(stage (i+k)).m+v.n)
    have g:D/R<(stage (i+k)).m:=by linarith only [le_,large]
    have ub:=(determinant_controls_rates (i+k)).2
    rw [(stay k).1,hn] at ub
    exact (not_lt_of_ge ub) ((div_lt_iff₀ rp).mp g)
  · by_contra! absent
    have stay (k:ℕ):(stage (i+k)).a=v.a ∧ (stage (i+k)).m=v.m:=by
      induction k with
      | zero=>exact ⟨rfl,rfl⟩
      | succ k ih=>
        have h:(stage (i+k)).contracting=true:=by
          cases e:(stage (i+k)).contracting <;> first | rfl | exact False.elim (absent (i+k) (by omega) e)
        change ((stage (i+k)).next.a=v.a ∧ (stage (i+k)).next.m=v.m)
        simpa [next,h] using ih
    let R:=rate v.a v.m
    obtain ⟨k,large⟩:=exists_nat_gt (D/R+(v.m:ℝ))
    have hi:=stage_height (i+k)
    have hm:=(stay k).2
    change 11+(i+k)≤(stage (i+k)).m+(stage (i+k)).n at hi
    have le_:(k:ℝ)≤(stage (i+k)).n+(v.m:ℝ):=by exact_mod_cast (by omega : k≤(stage (i+k)).n+v.m)
    have g:D/R<(stage (i+k)).n:=by linarith only [le_,large]
    have ub:=(determinant_controls_rates (i+k)).1
    rw [(stay k).1,hm] at ub
    exact (not_lt_of_ge ub) ((div_lt_iff₀ pp).mp g)
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- NestedTraceSlope
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set
noncomputable section
def low (v:TraceBracket):ℝ:=(v.b:ℝ)/v.n
def high (v:TraceBracket):ℝ:=(v.a:ℝ)/v.m
def middle (v:TraceBracket):ℝ:=(v.numerator:ℝ)/v.length
theorem middle_inside {v:TraceBracket} (r:Refinement v.a v.m v.b v.n):
    low v < middle v ∧ middle v < high v:=by
  have h:=r.invariants
  have mp:0 < (v.m:ℝ):=by exact_mod_cast (by have:=h.mp;omega : 0 < v.m)
  have np:0 < (v.n:ℝ):=by exact_mod_cast (by have:=h.np;omega : 0 < v.n)
  have len:0 < (v.m:ℝ)+(v.n:ℝ):=add_pos mp np
  have det:(v.a:ℝ)*v.n-(v.b:ℝ)*v.m=1:=by exact_mod_cast h.det
  unfold low high middle TraceBracket.length TraceBracket.numerator
  push_cast
  exact ⟨(div_lt_div_iff₀ np len).mpr (by nlinarith only [det]),(div_lt_div_iff₀ len mp).mpr (by nlinarith only [det])⟩
theorem nested_bounds:
    Monotone (fun i=>low (stage i)) ∧ Antitone (fun i=>high (stage i)):=by
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    have p:=(middle_inside (stage_refines i)).1.le
    change low (stage i) ≤ low (stage i).next
    unfold next;split
    · exact p
    · exact le_rfl
  · apply antitone_nat_of_succ_le
    intro i
    have p:=(middle_inside (stage_refines i)).2.le
    change high (stage i).next ≤ high (stage i)
    unfold next;split
    · exact le_rfl
    · exact p
theorem all_endpoints_ordered (i j:ℕ):low (stage i) < high (stage j):=by
  have gap (k:ℕ):low (stage k) < high (stage k):=
    (middle_inside (stage_refines k)).1.trans (middle_inside (stage_refines k)).2
  rcases le_total i j with le_|le_
  · exact (nested_bounds.1 le_).trans_lt (gap j)
  · exact (gap i).trans_le (nested_bounds.2 le_)
def traceSlope:ℝ:=sSup (range (fun i=>low (stage i)))
theorem trace_slope_strict (i:ℕ):low (stage i) < traceSlope ∧ traceSlope < high (stage i):=by
  have upper (j:ℕ):∀t∈range (fun i=>low (stage i)),t ≤ high (stage j):=by
    rintro t ⟨k,rfl⟩;exact (all_endpoints_ordered k j).le
  have above (j:ℕ):low (stage j) ≤ traceSlope:=le_csSup ⟨high (stage 0),upper 0⟩ (mem_range_self j)
  have below (j:ℕ):traceSlope ≤ high (stage j):=csSup_le (range_nonempty _) (upper j)
  obtain ⟨⟨j,ij,yes⟩,⟨k,ik,no⟩⟩:=later_trace_choices i
  have l:low (stage j) < low (stage (j+1)):=by
    change low (stage j) < low (stage j).next
    rw [next,if_pos yes];exact (middle_inside (stage_refines j)).1
  have u:high (stage (k+1)) < high (stage k):=by
    change high (stage k).next < high (stage k)
    rw [next,if_neg (by rw [no];decide)];exact (middle_inside (stage_refines k)).2
  exact ⟨(nested_bounds.1 ij).trans_lt (l.trans_le (above _)),(below _).trans_lt (u.trans_le (nested_bounds.2 ik))⟩
theorem trace_slope_inside (i:ℕ):(stage i).inside traceSlope:=by
  have h:=(stage_refines i).invariants
  have m:0 < ((stage i).m:ℝ):=by exact_mod_cast (by have:=h.mp;omega : 0 < (stage i).m)
  have n:0 < ((stage i).n:ℝ):=by exact_mod_cast (by have:=h.np;omega : 0 < (stage i).n)
  obtain ⟨l,u⟩:=trace_slope_strict i
  exact ⟨by simpa only [mul_comm traceSlope] using (div_lt_iff₀ n).mp l,
    by simpa only [mul_comm traceSlope] using (lt_div_iff₀ m).mp u⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- CommonContactSlope
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
noncomputable section
theorem excludes_rationals (q:ℚ):¬(∀i:ℕ,low (stage i) < (q:ℝ) ∧ (q:ℝ) < high (stage i)):=by
  intro h
  let v:=stage q.den
  have law:=(stage_refines q.den).invariants
  have m:0 < v.m:=by change 0 < (stage q.den).m;have:=law.mp;omega
  have n:0 < v.n:=by change 0 < (stage q.den).n;have:=law.np;omega
  have m':0 < (v.m:ℝ):=by exact_mod_cast m
  have n':0 < (v.n:ℝ):=by exact_mod_cast n
  have den:0 < (q.den:ℝ):=by exact_mod_cast q.den_pos
  obtain ⟨low_,high_⟩:=h q.den
  change (v.b:ℝ)/v.n < (q:ℝ) at low_
  change (q:ℝ) < (v.a:ℝ)/v.m at high_
  rw [Rat.cast_def] at low_ high_
  have l:(v.b:ℤ)*q.den < q.num*(v.n:ℤ):=by exact_mod_cast (div_lt_div_iff₀ n' den).mp low_
  have u:q.num*(v.m:ℤ) < v.a*(q.den:ℤ):=by exact_mod_cast (div_lt_div_iff₀ den m').mp high_
  have id:=(record_lattice (p:=q.num) (q:=(q.den:ℤ)) law.det).1
  change ((v.n:ℤ)*q.num-v.b*q.den)*(v.m:ℤ)+(v.a*q.den-(v.m:ℤ)*q.num)*(v.n:ℤ)=q.den at id
  have a:1 ≤ (v.n:ℤ)*q.num-v.b*q.den:=by rw [mul_comm (v.n:ℤ)];omega
  have b:1 ≤ v.a*q.den-(v.m:ℤ)*q.num:=by rw [mul_comm (v.m:ℤ)];omega
  have lm:=mul_le_mul_of_nonneg_right a (Int.natCast_nonneg v.m)
  have ln:=mul_le_mul_of_nonneg_right b (Int.natCast_nonneg v.n)
  have bound:((q.den:ℕ):ℤ) < (v.m:ℤ)+v.n:=by
    exact_mod_cast (show q.den < v.m+v.n by have:=stage_height q.den;change 11+q.den  ≤  v.m+v.n at this;omega)
  linarith only [id,lm,ln,bound]
theorem trace_slope_irrational:Irrational traceSlope:=by
  rintro ⟨q,eq⟩
  exact excludes_rationals q (eq ▸ trace_slope_strict)
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- UniformContactFrequency
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set Filter OMA.S_oeis_a048820
open scoped Topology
noncomputable section
theorem trace_slope_interval:1/6 < traceSlope ∧ traceSlope<1/5:=by
  simpa [low,high,stage] using trace_slope_strict 0
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- MechanicalWindowObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set
noncomputable section
def legalWindow (s:ℕ→Bool) (α:ℝ) (T L:ℕ):Prop:=
  ∀j r:ℕ,0 < r → j+r ≤ L → ⌊(r:ℝ)*α⌋ ≤ subcounts (zeroPrefix s) (T+j) r ∧
    subcounts (zeroPrefix s) (T+j) r ≤ ⌈(r:ℝ)*α⌉
theorem mechanical_window {s:ℕ→Bool} {α:ℝ} {T L:ℕ} (good:legalWindow s α T L):
    ∃β∈Ico (0:ℝ) 1,∀i < L,s (T+i)=digit α β i:=by
  let P:=subcounts (zeroPrefix s) T
  have z:P 0=0:=by simp [P,subcounts]
  have step (i j:ℕ) (ij:i < j) (jl:j ≤ L):|disc α P j-disc α P i| < 1:=by
    have bounds:=good i (j-i) (by omega) (by omega)
    have a:(⌊((j-i:ℕ):ℝ)*α⌋:ℝ) ≤ subcounts (zeroPrefix s) (T+i) (j-i):=by exact_mod_cast bounds.1
    have b:(subcounts (zeroPrefix s) (T+i) (j-i):ℝ) ≤ (⌈((j-i:ℕ):ℝ)*α⌉:ℤ):=by exact_mod_cast bounds.2
    change |disc α (subcounts (zeroPrefix s) T) j-disc α (subcounts (zeroPrefix s) T) i| < 1
    rw [shifted_disc _ _ _ _ _ ij.le,abs_lt];unfold disc
    constructor <;> linarith only [a,b,Int.lt_floor_add_one (((j-i:ℕ):ℝ)*α),Int.ceil_lt_add_one (((j-i:ℕ):ℝ)*α)]
  obtain ⟨β,unit,ints⟩:mechanicalPrefix α P L:=by
    apply (intercept_iff_spread z).mpr
    intro i il j jl
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (abs_lt.mp (step i j lt jl)).2
    · simp [eq]
    · linarith only [(abs_lt.mp (step j i gt il)).1]
  refine ⟨β,unit,?_⟩
  intro i il
  have h:=zero_delta s T i
  change P (i+1)-P i=(if s (T+i) then 0 else 1) at h
  unfold digit orbit;rw [ints (i+1) (by omega),ints i il.le]
  cases b:s (T+i) <;> simp [b] at h ⊢ <;> omega
theorem badly_approximable_windows {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃C:ℕ,∀T:ℕ,∀α:ℝ,Irrational α → 0 < α → α < 1 →
      ¬legalWindow (bit x) α T (400*(T+C+3)):=by
  obtain ⟨C,cap⟩:=bounded_repeat_excess xp bad
  refine ⟨C,?_⟩
  intro T α irr lo hi good
  obtain ⟨β,_,match_⟩:=mechanical_window good
  obtain ⟨a,b,t,ab,fit,large,eq⟩:=all_slopes_repeat irr lo hi β (T+C)
  have bnd:b+t≤400*(T+C+3):=fit
  have same:block (bit x) (T+a) t=block (bit x) (T+b) t:=by
    rw [transfer_block match_ a t (by omega),transfer_block match_ b t bnd,eq]
  have excess:=cap (T+a) (T+b) t (by omega) same
  omega
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TransientContactFactors
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
noncomputable section
theorem necessary_cutoff_growth {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀T L:ℕ,shortCounts traceSlope (zeroPrefix (fun p=>bit x (T+p))) L →
      L ≤ 400*(T+C+3):=by
  obtain ⟨C,ban⟩:=badly_approximable_windows c.unit.1 (c.bad hf)
  have ⟨l,u⟩:=trace_slope_interval
  refine ⟨C,?_⟩
  intro T L legal
  by_contra! large
  apply ban T traceSlope trace_slope_irrational (by linarith) (by linarith)
  intro j r rp fit
  have hit:=legal j r rp (by omega)
  rwa [shifted_zero_counts] at hit
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FastSelectedCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
open scoped Classical
noncomputable section
def updatedLength (v:TraceBracket):ℕ:=if v.contracting then v.n else v.m
def retainedLength (v:TraceBracket):ℕ:=if v.contracting then v.m else v.n
def newMagnitude (v:TraceBracket):ℝ:=|rate v.numerator v.length|
theorem selected_context_gap (i:ℕ):
    let v:=stage i
    let g:=bracket (stage_refines i) (trace_slope_inside i)
    g.contextSpan=updatedLength v ∧
      (if g.upperFailure then rate v.numerator v.length else -rate v.numerator v.length)=newMagnitude v:=by
  let v:=stage i
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  have next_:v.next.inside traceSlope:=trace_slope_inside (i+1)
  have sign:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at sign
  by_cases yes:v.contracting=true
  · rw [next,if_pos yes] at next_ sign
    have side:¬g.upperFailure:=by change ¬(v.length:ℝ)*traceSlope<(v.numerator:ℝ);exact not_lt_of_gt next_.1
    change g.contextSpan=updatedLength v ∧ (if g.upperFailure then _ else _)=newMagnitude v
    simp only [FareyBracket.contextSpan,side,if_false,updatedLength,yes,if_true,newMagnitude,abs_of_neg sign.2]
    exact ⟨rfl,rfl⟩
  · rw [next,if_neg yes] at next_ sign
    have side:g.upperFailure:=next_.2
    change g.contextSpan=updatedLength v ∧ (if g.upperFailure then _ else _)=newMagnitude v
    simp only [FareyBracket.contextSpan,side,if_true,updatedLength,yes,newMagnitude,abs_of_pos sign.1]
    exact ⟨rfl,rfl⟩
theorem stage_fast_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i T j:ℕ,
      let v:=stage i
      let h:=6*(j+1)
      N≤T → shortCounts traceSlope (zeroPrefix (fun r=>bit x (T+r))) v.length →
      h+1 < updatedLength v → 2/(4:ℝ)^j < newMagnitude v →
      shortCounts traceSlope (zeroPrefix (fun r=>bit x (T+h+1+r))) v.next.length:=by
  obtain ⟨N,fast⟩:=fast_window_legal hf c
  refine ⟨N,?_⟩
  intro i T j v h start legal fit margin
  let s:=fun r=>bit x (T+r)
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  let w:=bracket (stage_refines (i+1)) (trace_slope_inside (i+1))
  obtain ⟨span,sign⟩:=selected_context_gap i
  change g.contextSpan=updatedLength v at span
  change (if g.upperFailure then rate v.numerator v.length else -rate v.numerator v.length)=newMagnitude v at sign
  have gap:if g.upperFailure then 2/(4:ℝ)^j < rate v.numerator v.length else 2/(4:ℝ)^j < -rate v.numerator v.length:=by
    rw [←sign] at margin
    by_cases side:g.upperFailure <;> simpa only [side,if_true,if_false] using margin
  have ⟨lo,hi⟩:=trace_slope_interval
  have full (p:ℕ):mechanicalPrefix traceSlope (subcounts (zeroPrefix s) (h+1+p)) v.length:=
    fast T (h+1+p) j g (stage_refines i) trace_slope_irrational (by linarith) (by linarith) legal
      (span ▸ fit) (by omega) (by omega) gap
  have bounds:w.m≤v.length ∧ w.n≤v.length:=by
    change v.next.m≤v.length ∧ v.next.n≤v.length
    by_cases yes:v.contracting=true <;> simp [next,yes,TraceBracket.length]
  apply extend_short_counts w trace_slope_irrational bounds.1 bounds.2
  intro p d dp fit
  have base:⌊(d:ℝ)*traceSlope⌋ ≤ subcounts (zeroPrefix s) (h+1+p) d ∧ subcounts (zeroPrefix s) (h+1+p) d≤⌈(d:ℝ)*traceSlope⌉:=by
    by_cases b:d<v.length
    · exact legal (h+1+p) d dp b
    · have e:d=v.length:=by omega
      subst d;exact mechanical_total (full p)
  rw [shifted_zero_counts] at base
  rw [shifted_zero_counts,show T+h+1+p=T+(h+1+p) by omega]
  exact base
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- NonlastTraceStep
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def retainedMagnitude (v:TraceBracket):ℝ:=if v.contracting then upperMagnitude v else lowerMagnitude v
theorem same_update_size (i:ℕ) (same:(stage (i+1)).contracting=(stage i).contracting):
    retainedMagnitude (stage i)/4 < newMagnitude (stage i):=by
  let v:=stage i
  have s:=step_magnitude (i+1)
  have p:=selected_rate_signs (i+1)
  have p2:=selected_rate_signs (i+2)
  change (if v.next.contracting then _ else _) at s
  change (v.next.contracting=v.contracting) at same
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at p
  change 0<rate v.next.next.a v.next.next.m ∧ rate v.next.next.b v.next.next.n<0 at p2
  change retainedMagnitude v/4<newMagnitude v
  by_cases side:v.contracting=true
  · have next_:v.next.contracting=true:=same.trans side
    rw [if_pos next_] at s
    have drop:=s.2.1
    change upperMagnitude v.next < lowerMagnitude v.next-lowerMagnitude v.next.next at drop
    have pos:0<lowerMagnitude v.next.next:=neg_pos.mpr p2.2
    have left:0<upperMagnitude v.next:=p.1
    have cmp:upperMagnitude v.next/4 < lowerMagnitude v.next:=by linarith only [drop,pos,left]
    rw [next,if_pos side] at cmp p
    simpa only [retainedMagnitude,side,if_true,newMagnitude,abs_of_neg p.2,upperMagnitude,lowerMagnitude] using cmp
  · have next_:¬v.next.contracting=true:=fun e=>side (same ▸ e)
    rw [if_neg next_] at s
    have drop:=s.2.1
    change lowerMagnitude v.next/4 < upperMagnitude v.next-upperMagnitude v.next.next at drop
    have pos:0<upperMagnitude v.next.next:=p2.1
    have cmp:lowerMagnitude v.next/4 < upperMagnitude v.next:=by linarith only [drop,pos]
    rw [next,if_neg side] at cmp p
    simpa only [retainedMagnitude,side,Bool.false_eq_true,if_false,newMagnitude,abs_of_pos p.1,upperMagnitude,lowerMagnitude] using cmp
theorem retained_rate_gap (i:ℕ):
    1/(4*(2:ℝ)^(retainedLength (stage i))) ≤ retainedMagnitude (stage i):=by
  obtain ⟨up,dn⟩:=parent_rate_gaps i
  by_cases yes:(stage i).contracting=true
  · simpa only [retainedLength,retainedMagnitude,yes,if_true,upperMagnitude] using up
  · simpa only [retainedLength,retainedMagnitude,yes,Bool.false_eq_true,if_false,lowerMagnitude] using dn
theorem retained_length_big (i:ℕ):5 ≤ retainedLength (stage i):=by
  have law:=(stage_refines i).invariants
  unfold retainedLength
  split <;> first | exact law.mp | exact law.np
theorem nonlast_gap (i:ℕ) (same:(stage (i+1)).contracting=(stage i).contracting):
    2/(4:ℝ)^(retainedLength (stage i)+1) < newMagnitude (stage i):=by
  let b:=retainedLength (stage i)
  have p:32 ≤ (2:ℝ)^b:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (retained_length_big i))
  have pos:0<(2:ℝ)^b:=by positivity
  have rel:(4:ℝ)^(b+1)=4*((2:ℝ)^b)^2:=by rw [pow_succ,show (4:ℝ)=2^2 by norm_num,←pow_mul, Nat.mul_comm 2 b,pow_mul];ring
  have cmp:2/(4:ℝ)^(b+1) ≤ (1/(4*(2:ℝ)^b))/4:=by
    rw [rel, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) pos.le,pos]
  exact cmp.trans_lt ((div_le_div_of_nonneg_right (retained_rate_gap i) (by norm_num)).trans_lt (same_update_size i same))
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceRunPersistence
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def anchorLength (v:TraceBracket) (d:Bool):ℕ:=if d then v.m else v.n
def movingLength (v:TraceBracket) (d:Bool):ℕ:=if d then v.n else v.m
def anchorRate (v:TraceBracket) (d:Bool):ℝ:=if d then upperMagnitude v else lowerMagnitude v
def movingRate (v:TraceBracket) (d:Bool):ℝ:=if d then lowerMagnitude v else upperMagnitude v
theorem oriented_rates_positive (i:ℕ) (d:Bool):0<anchorRate (stage i) d ∧ 0 < movingRate (stage i) d:=by
  obtain ⟨a,b⟩:=selected_rate_signs i
  cases d <;> simp [anchorRate,movingRate,upperMagnitude,lowerMagnitude,a,b]
theorem dominant_selects (i:ℕ) (d:Bool) (large:2*anchorRate (stage i) d < movingRate (stage i) d):
    (stage i).contracting=d:=by
  let v:=stage i
  have r:=mediant_rate (stage_refines i)
  have h:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at h
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at r
  obtain ⟨c1,c2⟩:=correction_relative i
  have p:0<correction v:=(small_correction i).1
  have sign:=selected_rate_signs i
  change 0<rate v.a v.m ∧ rate v.b v.n<0 at sign
  change correction v < 3/4*rate v.a v.m at c1
  change correction v < 3/4*(-rate v.b v.n) at c2
  change v.contracting=d
  cases d <;> cases e:v.contracting <;> first | rfl | skip
  · change 2*(-rate v.b v.n)<rate v.a v.m at large
    rw [next,if_pos e] at h
    change _ ∧ rate v.numerator v.length<0 at h
    linarith only [large,h.2,r,p,sign.2]
  · change 2*rate v.a v.m< -rate v.b v.n at large
    rw [next,if_neg (by rw [e];decide)] at h
    change 0<rate v.numerator v.length ∧ _ at h
    linarith only [large,h.1,r,c1,sign.1]
theorem oriented_step (i:ℕ) (d:Bool) (side:(stage i).contracting=d):
    let v:=stage i
    anchorLength v.next d=anchorLength v d ∧ anchorRate v.next d=anchorRate v d ∧
    movingLength v.next d=movingLength v d+anchorLength v d ∧
    movingRate v d-2*anchorRate v d ≤ movingRate v.next d ∧ movingRate v.next d ≤ movingRate v d ∧
    newMagnitude v=movingRate v.next d:=by
  let v:=stage i
  have drift:=step_magnitude i
  have p:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at p
  have pos:= (oriented_rates_positive i d).1
  change (if v.contracting then _ else _) at drift
  change v.contracting=d at side
  dsimp only
  cases d
  · have no:¬v.contracting=true:=by rw [side];decide
    rw [if_neg no] at drift
    rw [next,if_neg no] at p
    change v.next.n=v.n ∧ lowerMagnitude v.next=lowerMagnitude v ∧
      v.next.m=v.m+v.n ∧ upperMagnitude v-2*lowerMagnitude v ≤ upperMagnitude v.next ∧
      upperMagnitude v.next ≤ upperMagnitude v ∧ newMagnitude v=upperMagnitude v.next
    refine ⟨by simp [next,no],drift.1,by simp [next,no,TraceBracket.length],?_,?_,?_⟩
    · change 0<lowerMagnitude v at pos;linarith only [drift.2.2,pos]
    · change 0<lowerMagnitude v at pos;linarith only [drift.2.1,pos]
    · simp only [newMagnitude,next,no,Bool.false_eq_true,if_false,upperMagnitude,abs_of_pos p.1]
  · rw [if_pos side] at drift
    rw [next,if_pos side] at p
    change v.next.m=v.m ∧ upperMagnitude v.next=upperMagnitude v ∧
      v.next.n=v.n+v.m ∧ lowerMagnitude v-2*upperMagnitude v ≤ lowerMagnitude v.next ∧
      lowerMagnitude v.next ≤ lowerMagnitude v ∧ newMagnitude v=lowerMagnitude v.next
    refine ⟨by simp [next,side],drift.1,by simp [next,side,TraceBracket.length,Nat.add_comm],?_,?_,?_⟩
    · change 0<upperMagnitude v at pos;linarith only [drift.2.2,pos]
    · change 0<upperMagnitude v at pos;linarith only [drift.2.1,pos]
    · simp only [newMagnitude,next,side,if_true,lowerMagnitude,abs_of_neg p.2]
theorem run_persistence (i r:ℕ) (d:Bool):
    let v:=stage i
    let p:=anchorRate v d
    let q:=movingRate v d
    2*((r:ℝ)+1)*p<q → ∀k ≤ r,
      let w:=stage (i+k)
      w.contracting=d ∧ anchorRate w d=p ∧ anchorLength w d=anchorLength v d ∧
      movingLength w d=movingLength v d+k*anchorLength v d ∧
      q-2*(k:ℝ)*p ≤ movingRate w d:=by
  intro v p q far k cap
  have pp:0<p:=(oriented_rates_positive i d).1
  induction k with
  | zero=>
    have rp:0 ≤ (r:ℝ)*p:=mul_nonneg (Nat.cast_nonneg _) pp.le
    exact ⟨dominant_selects i d (by change 2*p<q;linarith only [far,rp]),rfl,rfl,by simp [v],by simp [q,v]⟩
  | succ k ih=>
    obtain ⟨side,ap,al,ml,rate_⟩:=ih (by omega)
    let z:=stage (i+k)
    obtain ⟨cl,cr,move,change_,_,_⟩:=oriented_step (i+k) d side
    change anchorRate z d=p at ap
    have rate':q-2*((k+1:ℕ):ℝ)*p ≤ movingRate z.next d:=by
      change movingRate z d-2*anchorRate z d ≤ movingRate z.next d at change_
      change q-2*(k:ℝ)*p ≤ movingRate z d at rate_
      rw [ap] at change_;push_cast;nlinarith only [rate_,change_]
    have cr':anchorRate z.next d=p:=cr.trans ap
    have order:z.next.contracting=d:=by
      apply dominant_selects (i+(k+1)) d
      change 2*anchorRate z.next d < movingRate z.next d
      rw [cr']
      have fit:((k+1:ℕ):ℝ) ≤ r:=by exact_mod_cast cap
      nlinarith only [far,rate',mul_le_mul_of_nonneg_right fit pp.le]
    exact ⟨order,cr',cl.trans al,by change movingLength (stage (i+k)).next d=_;rw [move,ml,al,Nat.succ_mul];omega,rate'⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TwoStepLengthGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
def lengthBudget (i:ℕ):ℕ:=(stage i).length+(stage (i+1)).length
def ordinaryStep (i:ℕ):Prop:=(stage (i+1)).contracting=(stage i).contracting ∧
    9*retainedLength (stage i) ≤ updatedLength (stage i)
theorem next_retained_sum (v:TraceBracket):v.next.length=v.length+retainedLength v ∧
    v.length=updatedLength v+retainedLength v:=by
  by_cases h:v.contracting=true <;> simp [next,h,TraceBracket.length,updatedLength,retainedLength] <;> omega
theorem retained_at_switch {v:TraceBracket} (sw:v.next.contracting≠v.contracting):
    retainedLength v.next=v.length:=by
  cases a:v.contracting <;> cases b:v.next.contracting <;> simp_all [retainedLength,next]
theorem budget_increase (i:ℕ):lengthBudget i+retainedLength (stage i) ≤ lengthBudget (i+1):=by
  have h:=(next_retained_sum (stage i)).1
  have k:=(next_retained_sum (stage (i+1))).1
  change (stage (i+1)).length=_ at h
  change (stage (i+2)).length=_ at k
  change (stage i).length+(stage (i+1)).length+retainedLength (stage i) ≤ (stage (i+1)).length+(stage (i+2)).length
  omega
theorem budget_growth_at_slow_step (i:ℕ) (bad:¬ordinaryStep i):31*lengthBudget i ≤ 30*lengthBudget (i+1):=by
  let v:=stage i
  let a:=updatedLength v
  let b:=retainedLength v
  let c:=retainedLength v.next
  have ⟨h,l⟩:=next_retained_sum v
  have k:=(next_retained_sum v.next).1
  change v.next.length=v.length+b at h
  change v.length=a+b at l
  change v.next.next.length=v.next.length+c at k
  change 31*(v.length+v.next.length) ≤ 30*(v.next.length+v.next.next.length)
  by_cases sw:v.next.contracting=v.contracting
  · have small:¬9*b ≤ a:=fun e=>bad ⟨sw,e⟩
    omega
  · have big:c=v.length:=retained_at_switch sw
    omega
theorem power_budget_slow {X Y:ℕ} (grow:31*X ≤ 30*Y):3*X^64 ≤ Y^64:=by
  have bound:=Nat.pow_le_pow_left grow 64
  rw [mul_pow,mul_pow] at bound
  have exact_:3*30^64 ≤ 31^64:=(by decide)
  have low:=Nat.mul_le_mul_right (X^64) exact_
  have all_:30^64*(3*X^64) ≤ 30^64*Y^64:=by
    calc 30^64*(3*X^64)=(3*30^64)*X^64:=by ring
         _ ≤ 31^64*X^64:=low
         _ ≤ 30^64*Y^64:=bound
  exact Nat.le_of_mul_le_mul_left all_ (by positivity)
theorem power_budget_fast {X Y b:ℕ} (big:11 ≤ X) (grow:X+b ≤ Y):
    X^64+9*b ≤ Y^64:=by
  have xy:X ≤ Y:=by omega
  have pow_:X^63 ≤ Y^63:=Nat.pow_le_pow_left xy _
  have nine:9 ≤ X^63:=(by decide : 9 ≤ 11^63).trans (Nat.pow_le_pow_left big _)
  calc
    X^64+9*b ≤ X^63*X+X^63*b:=by rw [pow_succ];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ nine) _
    _ = X^63*(X+b):=by ring
    _ ≤ Y^63*Y:=Nat.mul_le_mul pow_ grow
    _ = Y^64:=(pow_succ Y 63).symm
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- SelectedStageCutoffs
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section
def stageLegal (x:ℝ) (i T:ℕ):Prop:=
  shortCounts traceSlope (zeroPrefix (fun p=>bit x (T+p))) (stage i).length
theorem stage_legal_later {x:ℝ} {i T S:ℕ} (le_:T ≤ S) (legal:stageLegal x i T):stageLegal x i S:=by
  intro p d pos fit
  have h:=legal (S-T+p) d pos fit
  rw [shifted_zero_counts,show T+(S-T+p)=S+p by omega] at h
  rwa [shifted_zero_counts]
theorem stage_coarse_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀i T,stageLegal x i T → ∃S, T ≤ S ∧ S < 2*T+18*(stage i).length+C ∧ stageLegal x (i+1) S:=by
  obtain ⟨C,advance⟩:=record_step_counts_interior hf c
  refine ⟨C,?_⟩
  intro i T legal
  let v:=stage i
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  have side:=(inside_parent (v:=v) (trace_slope_inside (i+1))).2
  obtain ⟨S,w,after_,cut,coords,_,new_⟩:=advance T g (stage_refines i) trace_slope_irrational legal side
  refine ⟨S,after_,cut,?_⟩
  change (if (christoffelTrace v.numerator v.length).toNat^2 < 2^v.length then
    w.a=v.a ∧ w.m=v.m ∧ w.b=v.numerator ∧ w.n=v.length else
    w.a=v.numerator ∧ w.m=v.length ∧ w.b=v.b ∧ w.n=v.n) at coords
  have len:v.next.length=w.m+w.n:=by
    by_cases yes:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
    · rw [if_pos yes] at coords
      simp only [next,contracting,yes,decide_true,if_true];change v.m+v.length=_;rw [coords.2.1,coords.2.2.2]
    · rw [if_neg yes] at coords
      simp only [next,contracting,yes,decide_false,Bool.false_eq_true,if_false];change v.length+v.n=_;rw [coords.2.1,coords.2.2.2]
  change shortCounts traceSlope _ v.next.length
  rwa [len]
theorem ordinary_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i T,N ≤ T → stageLegal x i T → ordinaryStep i →
      ∃S,T ≤ S ∧ S ≤ T+9*retainedLength (stage i) ∧ stageLegal x (i+1) S:=by
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨N,?_⟩
  intro i T after_ legal normal
  let b:=retainedLength (stage i)
  obtain ⟨same,room⟩:=normal
  have big:5 ≤ b:=retained_length_big i
  have size:6*((b+1)+1)+1 < updatedLength (stage i):=by change 9*b ≤ _ at room;omega
  have result:=fast i T (b+1) after_ legal size (nonlast_gap i same)
  exact ⟨T+6*((b+1)+1)+1,by omega,by change _ ≤ T+9*b;omega,result⟩
theorem polynomial_stage_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃K:ℕ,∀i,∃T,T ≤ K*(lengthBudget i)^64 ∧ stageLegal x i T:=by
  obtain ⟨C,slow⟩:=stage_coarse_cutoff hf c
  obtain ⟨N,fast⟩:=ordinary_cutoff hf c
  obtain ⟨B,initial⟩:=initial_farey_counts_interior hf c
  obtain ⟨lo,hi⟩:=trace_slope_interval
  let K:=B+N+C+20
  have kp:0<K:=by dsimp [K];omega
  refine ⟨K,fun i=>?_⟩
  have all_ (i:ℕ):∃T,N ≤ T ∧ T ≤ K*(lengthBudget i)^64 ∧ stageLegal x i T:=by
    induction i with
    | zero=>
      have first:stageLegal x 0 B:=initial _ trace_slope_irrational lo hi
      have base:0<(lengthBudget 0)^64:=pow_pos (by decide +kernel) _
      exact ⟨B+N,by omega,(by dsimp [K];omega : B+N ≤ K).trans (Nat.le_mul_of_pos_right _ base),
        stage_legal_later (by omega) first⟩
    | succ i ih=>
      obtain ⟨T,late,bnd,legal⟩:=ih
      let X:=lengthBudget i
      let Y:=lengthBudget (i+1)
      let L:=(stage i).length
      have len:11 ≤ L:=(by omega : 11 ≤ 11+i).trans (stage_height i)
      have XL:L ≤ X:=Nat.le_add_right _ _
      have Xbig:11 ≤ X:=len.trans XL
      have XL':L ≤ X^64:=XL.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<X) (by decide : 1 ≤ 64))
      by_cases normal:ordinaryStep i
      · obtain ⟨S,st,cap,good⟩:=fast i T late legal normal
        have pow_:=power_budget_fast Xbig (budget_increase i)
        let b:=retainedLength (stage i)
        have adds:9*b ≤ K*(9*b):=Nat.le_mul_of_pos_left _ kp
        refine ⟨S,by omega,cap.trans ?_,good⟩
        calc T+9*b ≤ K*X^64+K*(9*b):=Nat.add_le_add bnd adds
             _ = K*(X^64+9*b):=by ring
             _ ≤ K*Y^64:=Nat.mul_le_mul_left _ pow_
      · obtain ⟨S,st,cap,good⟩:=slow i T legal
        have grow:=power_budget_slow (budget_growth_at_slow_step i normal)
        have room:18+C ≤ K:=by dsimp [K];omega
        have bound:18*L+C ≤ K*X^64:=by
          calc 18*L+C ≤ 18*L+C*L:=Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
               _ = (18+C)*L:=by ring
               _ ≤ K*X^64:=Nat.mul_le_mul room XL'
        refine ⟨S,by omega,cap.le.trans ?_,good⟩
        change 2*T+18*L+C ≤ K*Y^64
        calc 2*T+18*L+C ≤ 3*(K*X^64):=by change T ≤ K*X^64 at bnd;omega
             _ = K*(3*X^64):=by ring
             _ ≤ K*Y^64:=Nat.mul_le_mul_left _ grow
  obtain ⟨T,_,b,g⟩:=all_ i
  exact ⟨T,b,g⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- CutoffScaleEstimates
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Filter TraceBracket
open scoped Topology
noncomputable section
theorem small_context_for_polynomial (P:ℕ) (A:ℝ) (ap:0<A):
    ∃B:ℕ,∀b ≥ B,∃j:ℕ,1000*(6*(j+1)+1) ≤ b ∧
        2/(4:ℝ)^j < 1/(A*(b:ℝ)^P):=by
  let M:ℕ:=20000
  have bigM:0<(M:ℝ):=by norm_num [M]
  let D:ℝ:=2*A*(2*(M:ℝ))^P
  have dp:0<D:=by dsimp [D];positivity
  have near:∀ᶠ j:ℕ in atTop,(j:ℝ)^P/(4:ℝ)^j<1/D:=
    (tendsto_pow_const_div_const_pow_of_one_lt P (by norm_num : (1:ℝ)<4)).eventually_lt_const (one_div_pos.mpr dp)
  obtain ⟨J,large⟩:=eventually_atTop.mp near
  refine ⟨M*(J+2),?_⟩
  intro b cap
  let j:=b/M
  have divj:M*j ≤ b:=Nat.mul_div_le b M
  have room:b < M*(j+1):=by
    have rem:=Nat.mod_lt b (by decide : 0<M)
    have eq:=Nat.mod_add_div b M
    rw [Nat.mul_add] ;dsimp [j];omega
  have jp:1 ≤ j:=by
    have t:=Nat.le_div_iff_mul_le (by decide : 0<M) |>.mpr (show (J+2)*M ≤ b by rw [Nat.mul_comm];exact cap)
    dsimp [j];omega
  have late:J ≤ j:=by apply (Nat.le_div_iff_mul_le (by decide : 0<M)).mpr;rw [Nat.mul_comm];exact (Nat.mul_le_mul_left M (by omega : J ≤ J+2)).trans cap
  have bpos:0<(b:ℝ):=by exact_mod_cast (by dsimp [M] at cap;omega : 0<b)
  have bj:(b:ℝ) ≤ (2*(M:ℝ))*(j:ℝ):=by
    exact_mod_cast (show b ≤ 2*M*j by dsimp [M] at room ⊢;omega)
  have pow_:=pow_le_pow_left₀ bpos.le bj P
  rw [mul_pow] at pow_
  have close:=large j late
  have up:0<(4:ℝ)^j:=by positivity
  have step:(j:ℝ)^P*D < (4:ℝ)^j:=by
    have k:=(div_lt_div_iff₀ up dp).mp close;simpa using k
  have total:2*(A*(b:ℝ)^P) < (4:ℝ)^j:=by
    calc 2*(A*(b:ℝ)^P) ≤ (2*A)*((2*M)^P*(j:ℝ)^P):=by
           rw [←mul_assoc];exact mul_le_mul_of_nonneg_left pow_ (by positivity)
         _ = (j:ℝ)^P*D:=by dsimp [D];ring
         _ < _:=step
  exact ⟨j,by dsimp [M] at divj;omega,(div_lt_div_iff₀ up (mul_pos ap (pow_pos bpos P))).mpr (by simpa using total)⟩
theorem long_birth_margin {a b:ℕ} {p q:ℝ} (big:100 ≤ b) (small:a ≤ b) (pp:0<p)
    (tiny:p < 1/(b:ℝ)^70) (det:1/5<(b:ℝ)*q+(a:ℝ)*p):
    1/(10*(b:ℝ))+2*((b:ℝ)^67+3)*p < q:=by
  have bpos:0<(b:ℝ):=by exact_mod_cast (by omega : 0<b)
  have one:1 ≤ (b:ℝ):=by exact_mod_cast (by omega : 1 ≤ b)
  have hundred:(100:ℝ) ≤ b:=by exact_mod_cast big
  have w:3 ≤ (b:ℝ)^67:=by
    have h: (b:ℝ)^1 ≤ (b:ℝ)^67:=pow_le_pow_right₀ one (by decide);rw [pow_one] at h;linarith
  have factor:100*(b:ℝ)*((b:ℝ)^67+3) ≤ (b:ℝ)^70:=by
    have ls:100*((b:ℝ)^67+3) ≤ 200*(b:ℝ)^67:=by linarith
    have hi:(200:ℝ) ≤ (b:ℝ)^2:=by nlinarith only [sq_nonneg ((b:ℝ)-100),hundred]
    calc 100*(b:ℝ)*((b:ℝ)^67+3) ≤ (b:ℝ)*(200*(b:ℝ)^67):=by nlinarith only [mul_le_mul_of_nonneg_left ls bpos.le]
         _ ≤ (b:ℝ)*((b:ℝ)^2*(b:ℝ)^67):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (by positivity)) bpos.le
         _ = (b:ℝ)^70:=by ring
  have pbound:= (lt_div_iff₀ (pow_pos bpos 70)).mp tiny
  have multi:=mul_le_mul_of_nonneg_right factor pp.le
  have a:(a:ℝ)*p ≤ (b:ℝ)*p:=mul_le_mul_of_nonneg_right (by exact_mod_cast small) pp.le
  have pospow:0 ≤ ((b:ℝ)^67)*((b:ℝ)*p):=by positivity
  have frac:1/(10*(b:ℝ))*(b:ℝ)=1/10:=by field_simp
  apply (mul_lt_mul_iff_left₀ bpos).mp
  nlinarith only [det,pbound,multi,a,pospow,frac,mul_pos bpos pp]
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- TraceBirthData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
theorem oriented_length (v:TraceBracket) (d:Bool):v.length=anchorLength v d+movingLength v d:=by
  cases d <;> simp [anchorLength,movingLength,TraceBracket.length,Nat.add_comm]
theorem oriented_determinant (v:TraceBracket) (d:Bool):
    logDet v=(anchorLength v d:ℝ)*movingRate v d+(movingLength v d:ℝ)*anchorRate v d:=by
  cases d <;> dsimp [anchorLength,movingLength,anchorRate,movingRate,upperMagnitude,lowerMagnitude,logDet] <;> ring
theorem birth_coordinates (i:ℕ):
    let v:=stage i
    let d:=!v.contracting
    anchorLength v.next d=v.length ∧ movingLength v.next d ≤ v.length ∧ anchorRate v.next d=newMagnitude v:=by
  let v:=stage i
  have s:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at s
  change anchorLength v.next (!v.contracting)=v.length ∧ movingLength v.next (!v.contracting) ≤ v.length ∧ anchorRate v.next (!v.contracting)=newMagnitude v
  cases e:v.contracting
  · rw [next,if_neg (by rw [e];decide)] at s
    simp [e,next,anchorLength,movingLength,anchorRate,newMagnitude,upperMagnitude,TraceBracket.length]
    exact (abs_of_pos s.1).symm
  · rw [next,if_pos e] at s
    simp [e,next,anchorLength,movingLength,anchorRate,newMagnitude,lowerMagnitude,TraceBracket.length]
    exact (abs_of_neg s.2).symm
theorem large_birth_run (i:ℕ):
    let v:=stage i
    let b:=v.length
    let d:=!v.contracting
    let r:=b^67
    100 ≤ b → newMagnitude v < 1/(b:ℝ)^70 →
    ∀k ≤ r+1,
      let z:=stage ((i+1)+k)
      z.contracting=d ∧ anchorLength z d=b ∧
      movingLength z d=movingLength v.next d+k*b ∧
      1/(10*(b:ℝ)) < movingRate z d:=by
  intro v b d r big tiny
  let w:=v.next
  let a:=movingLength w d
  let p:=anchorRate w d
  let q:=movingRate w d
  obtain ⟨born,short,eq⟩:=birth_coordinates i
  change anchorLength w d=b at born
  change a ≤ b at short
  change p=newMagnitude v at eq
  have pp:0<p:=(oriented_rates_positive (i+1) d).1
  have det:1/5 < (b:ℝ)*q+(a:ℝ)*p:=by
    have h:1/5 < logDet w:=(determinant_bounds (i+1)).1
    rwa [oriented_determinant w d,born] at h
  have margin:=long_birth_margin big short pp (eq.symm ▸ tiny) det
  have br:0<(b:ℝ):=by exact_mod_cast (by omega : 0<b)
  have pos:0<1/(10*(b:ℝ)):=by positivity
  have cast_:((r:ℕ):ℝ)=(b:ℝ)^67:=by simp [r]
  have far:2*(((r+1:ℕ):ℝ)+1)*p < q:=by
    rw [Nat.cast_add_one,cast_];nlinarith only [margin,pos,pp]
  intro k cap
  obtain ⟨side,_,al,ml,lower⟩:=run_persistence (i+1) (r+1) d far k cap
  change anchorLength (stage ((i+1)+k)) d=anchorLength w d at al
  change movingLength (stage ((i+1)+k)) d=a+k*anchorLength w d at ml
  change q-2*(k:ℝ)*p ≤ movingRate (stage ((i+1)+k)) d at lower
  have kr:(k:ℝ) ≤ (b:ℝ)^67+1:=by rw [←cast_,←Nat.cast_add_one];exact_mod_cast cap
  exact ⟨side,al.trans born,born ▸ ml,by nlinarith only [margin,lower,mul_le_mul_of_nonneg_right kr pp.le,pp]⟩
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- GrowingTraceParents
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section
theorem parent_lengths_mono:
    Monotone (fun i=>(stage i).m) ∧ Monotone (fun i=>(stage i).n):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro i
  · change (stage i).m ≤ (stage i).next.m
    unfold next;split <;> simp [TraceBracket.length]
  · change (stage i).n ≤ (stage i).next.n
    unfold next;split <;> simp [TraceBracket.length]
theorem both_parents_grow (B:ℕ):∃I:ℕ,∀i ≥ I,B ≤ min (stage i).m (stage i).n:=by
  obtain ⟨⟨u,uh,uc⟩,⟨d,dh,dc⟩⟩:=later_trace_choices B
  have l:(stage (u+1)).n=(stage u).length:=by change (stage u).next.n=_;simp [next,uc]
  have h:(stage (d+1)).m=(stage d).length:=by change (stage d).next.m=_;simp [next,dc]
  refine ⟨max (u+1) (d+1),fun i fit=>le_min ?_ ?_⟩
  · have le_:=parent_lengths_mono.1 (by omega : d+1 ≤ i)
    change (stage (d+1)).m ≤ (stage i).m at le_
    rw [h] at le_;have:=stage_height d;omega
  · have le_:=parent_lengths_mono.2 (by omega : u+1 ≤ i)
    change (stage (u+1)).n ≤ (stage i).n at le_
    rw [l] at le_;have:=stage_height u;omega
theorem inherited_rate_floor {B:ℕ} (big:7 ≤ B)
    (lower:∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i)):
    ∀i,let v:=stage i
      (B ≤ v.m → 1/(v.m:ℝ)^70 ≤ upperMagnitude v) ∧
      (B ≤ v.n → 1/(v.n:ℝ)^70 ≤ lowerMagnitude v):=by
  intro i
  induction i with
  | zero=>change (B ≤ 5 → _) ∧ (B ≤ 6 → _);constructor <;> omega
  | succ i ih=>
    let v:=stage i
    change (B ≤ v.m → _) ∧ (B ≤ v.n → _) at ih
    change (B ≤ v.next.m → 1/(v.next.m:ℝ)^70 ≤ upperMagnitude v.next) ∧
      (B ≤ v.next.n → 1/(v.next.n:ℝ)^70 ≤ lowerMagnitude v.next)
    have coord:=(birth_coordinates i).2.2
    change anchorRate v.next (!v.contracting)=newMagnitude v at coord
    cases e:v.contracting
    · simp [e,next,upperMagnitude,anchorRate] at coord
      have eq:newMagnitude v=rate v.numerator v.length:=coord.symm
      simpa [e,next,upperMagnitude,lowerMagnitude] using
        (And.intro (fun fit:B ≤ v.length=>(lower i fit).trans_eq eq) ih.2)
    · simp [e,next,lowerMagnitude,anchorRate] at coord
      have eq:newMagnitude v= -rate v.numerator v.length:=coord.symm
      simpa [e,next,upperMagnitude,lowerMagnitude] using
        (And.intro ih.1 (fun fit:B ≤ v.length=>(lower i fit).trans_eq eq))
theorem polynomial_parent_lengths {B:ℕ} (big:7 ≤ B)
    (lower:∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i))
    (i:ℕ) (late:B ≤ min (stage i).m (stage i).n):
    let v:=stage i
    (v.length:ℝ) ≤ (1+(logDet (stage 0)+9/128))*((min v.m v.n:ℕ):ℝ)^70:=by
  let v:=stage i
  let D:=logDet (stage 0)+9/128
  obtain ⟨a,b⟩:=inherited_rate_floor big lower i
  obtain ⟨h,k⟩:=determinant_controls_rates i
  change (v.n:ℝ)*upperMagnitude v ≤ D at h
  change (v.m:ℝ)*lowerMagnitude v ≤ D at k
  obtain ⟨lm,ln⟩:=le_min_iff.mp late
  have both {s t:ℕ} {q:ℝ} (sz:B ≤ s) (floor_:1/(s:ℝ)^70 ≤ q) (bound:(t:ℝ)*q ≤ D):
      (s:ℝ)+t ≤ (1+D)*(s:ℝ)^70:=by
    have one:1 ≤ (s:ℝ):=by exact_mod_cast (by omega : 1 ≤ s)
    have pos:0<(s:ℝ)^70:=by positivity
    have slope:1 ≤ q*(s:ℝ)^70:=(div_le_iff₀ pos).mp floor_
    have ratio:(t:ℝ) ≤ D*(s:ℝ)^70:=by
      nlinarith only [mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg t (α:=ℝ)),mul_le_mul_of_nonneg_right bound pos.le]
    have own:(s:ℝ) ≤ (s:ℝ)^70:=by simpa using (pow_le_pow_right₀ one (by decide : 1 ≤ 70))
    linarith only [ratio,own]
  change ((v.m+v.n:ℕ):ℝ) ≤ (1+D)*((min v.m v.n:ℕ):ℝ)^70
  rw [Nat.cast_add]
  by_cases left:v.m ≤ v.n
  · rw [Nat.min_eq_left left];exact both (s:=v.m) (t:=v.n) (q:=upperMagnitude v) lm (a lm) h
  · have right:v.n ≤ v.m:=by omega
    rw [Nat.min_eq_right right,add_comm (v.m:ℝ) (v.n:ℝ)]
    exact both (s:=v.n) (t:=v.m) (q:=lowerMagnitude v) ln (b ln) k
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- LongRunCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section
theorem long_run_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i j:ℕ,
    let v:=stage i
    let b:=v.length
    let r:=b^67
    let g:=6*(j+1)+1
    100 ≤ b → newMagnitude v < 1/(b:ℝ)^70 → g<b → 2/(4:ℝ)^j < 1/(10*(b:ℝ)) →
    ∀T, N ≤ T → stageLegal x ((i+1)+1) T →
      stageLegal x ((i+1)+(r+1)) (T+r*g) ∧ r*b ≤ (stage ((i+1)+(r+1))).length:=by
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨N,?_⟩
  intro i j v b r g big tiny fit gap T late legal
  let d:=!v.contracting
  have persist:=large_birth_run i big tiny
  let a:=movingLength v.next d
  change ∀k ≤ r+1, (stage ((i+1)+k)).contracting=d ∧ anchorLength (stage ((i+1)+k)) d=b ∧
    movingLength (stage ((i+1)+k)) d=a+k*b ∧ 1/(10*(b:ℝ)) < movingRate (stage ((i+1)+k)) d at persist
  have each (k:ℕ) (cap:k ≤ r):stageLegal x ((i+1)+(k+1)) (T+k*g):=by
    induction k with
    | zero=>simpa only [zero_mul,Nat.add_zero] using legal
    | succ k ih=>
      let z:=stage ((i+1)+(k+1))
      obtain ⟨side,al,ml,_⟩:=persist (k+1) (by omega)
      obtain ⟨_,_,_,nextRate⟩:=persist (k+2) (by omega)
      have side':z.contracting=d:=side
      change movingLength z d=a+(k+1)*b at ml
      have len:b ≤ movingLength z d:=by rw [ml,Nat.succ_mul];omega
      have room:g<updatedLength z:=by
        have e:updatedLength z=movingLength z d:=by simp only [updatedLength,movingLength,side']
        exact e ▸ fit.trans_le len
      have step: newMagnitude z=movingRate z.next d:=(oriented_step _ d side).2.2.2.2.2
      have diff:2/(4:ℝ)^j<newMagnitude z:=step ▸ gap.trans nextRate
      have hit:=fast ((i+1)+(k+1)) (T+k*g) j (by omega) (ih (by omega)) room diff
      change stageLegal x ((i+1)+((k+1)+1)) (T+k*g+6*(j+1)+1) at hit
      have id:T+(k+1)*g=T+k*g+6*(j+1)+1:=by
        rw [Nat.succ_mul];change T+(k*g+(6*(j+1)+1))=T+k*g+6*(j+1)+1;omega
      rwa [id]
  refine ⟨each r le_rfl,?_⟩
  obtain ⟨_,al,ml,_⟩:=persist (r+1) le_rfl
  rw [oriented_length _ d,al,ml,Nat.succ_mul]
  omega
theorem large_length_budget (i:ℕ):
    lengthBudget ((i+1)+1) ≤ 12*(stage i).length:=by
  have one (k:ℕ):(stage (k+1)).length ≤ 2*(stage k).length:=by
    have ⟨up,l⟩:=next_retained_sum (stage k)
    change (stage k).next.length ≤ 2*(stage k).length
    omega
  have a:=one i
  have b:=one (i+1)
  have c:=one ((i+1)+1)
  unfold lengthBudget
  omega
theorem cutoff_multiplier {b K N C:ℕ} (big:1000*(K*12^64+N+C+4) ≤ b):
    800*(K*(12*b)^64+N+C+3) < b^67*b:=by
  have pos:1 ≤ b:=by omega
  have u:1 ≤ b^64:=Nat.one_le_pow _ _ pos
  have b3:b ≤ b^4:=by simpa using Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1 ≤ 4)
  have high:800*(K*12^64+N+C+3)<b^4:=by omega
  have rhs:=Nat.mul_lt_mul_of_pos_right high (by omega : 0<b^64)
  have inc:=Nat.le_mul_of_pos_right (N+C+3) (by omega : 0<b^64)
  rw [mul_pow]
  calc
    800*(K*(12^64*b^64)+N+C+3) ≤ 800*((K*12^64+N+C+3)*b^64):=by
      rw [show (K*12^64+N+C+3)*b^64=K*(12^64*b^64)+(N+C+3)*b^64 by ring];omega
    _ = (800*(K*12^64+N+C+3))*b^64:=by ring
    _ < b^4*b^64:=rhs
    _ = b^67*b:=by ring
theorem eventual_rate_lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃B:ℕ,∀i, B ≤ (stage i).length → 1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i):=by
  obtain ⟨N,advance⟩:=long_run_cutoff hf c
  obtain ⟨K,poly⟩:=polynomial_stage_cutoff hf c
  obtain ⟨C,require_⟩:=necessary_cutoff_growth hf c
  obtain ⟨B,context⟩:=small_context_for_polynomial 1 10 (by norm_num)
  refine ⟨max (max 100 B) (1000*(K*12^64+N+C+4)),?_⟩
  intro i big
  let v:=stage i
  let b:=v.length
  let r:=b^67
  change max (max 100 B) _ ≤ b at big
  by_contra! tiny
  have ⟨j,cost,gap⟩:=context b (by omega)
  rw [pow_one] at gap
  let g:=6*(j+1)+1
  change 1000*g ≤ b at cost
  have size:g<b:=by dsimp [g] at *;omega
  obtain ⟨T,bound,legal⟩:=poly ((i+1)+1)
  have limit:T ≤ K*(12*b)^64:=bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (large_length_budget i) _))
  obtain ⟨more,length_⟩:=advance i j (by change 100 ≤ b;omega) tiny size gap (T+N) (by omega) (stage_legal_later (by omega) legal)
  have required:=require_ (T+N+r*g) _ more
  have contradiction_:=cutoff_multiplier (b:=b) (K:=K) (N:=N) (C:=C) (by omega)
  have grow:=Nat.mul_le_mul_left r cost
  change r*b ≤ (stage ((i+1)+(r+1))).length at length_
  change (stage ((i+1)+(r+1))).length ≤ 400*(T+N+r*g+C+3) at required
  change 800*(K*(12*b)^64+N+C+3)<r*b at contradiction_
  rw [show r*(1000*g)=1000*(r*g) by ring] at grow
  omega
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- SublinearContactCutoffs
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section
theorem eventual_small_increment {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃I N:ℕ,∀i ≥ I,∀T ≥ N,stageLegal x i T →
      ∃S, T ≤ S ∧ 1000*(S-T) ≤ retainedLength (stage i) ∧ stageLegal x (i+1) S:=by
  obtain ⟨B₀,lb⟩:=eventual_rate_lower hf c
  let B:=max 7 B₀
  have lower (i:ℕ) (fit:B ≤ (stage i).length):1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i):=
    lb i ((Nat.le_max_right _ _).trans fit)
  let D:=1+(logDet (stage 0)+9/128)
  have dp:0<D:=by
    have h:=initial_determinant;dsimp [D];linarith only [h]
  obtain ⟨B₁,short⟩:=small_context_for_polynomial 4900 (D^70) (pow_pos dp 70)
  obtain ⟨I,both⟩:=both_parents_grow (max B B₁)
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨I,N,?_⟩
  intro i large T late legal
  let v:=stage i
  let a:=min v.m v.n
  have len:max B B₁ ≤ a:=both i large
  have b1:B₁ ≤ a:=(Nat.le_max_right _ _).trans len
  have bi:B ≤ a:=(Nat.le_max_left _ _).trans len
  obtain ⟨j,cost,gap⟩:=short a b1
  have ling:(v.length:ℝ) ≤ D*(a:ℝ)^70:=polynomial_parent_lengths (Nat.le_max_left _ _) lower i bi
  have apos:0<(a:ℝ):=by exact_mod_cast (by dsimp [B] at bi;omega : 0<a)
  have alen:a ≤ v.length:=(Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have lengthpos:0<(v.length:ℝ):=by exact_mod_cast (by dsimp [B] at bi;omega : 0<v.length)
  have pl:=pow_le_pow_left₀ lengthpos.le ling 70
  rw [mul_pow,←pow_mul] at pl
  have high:2/(4:ℝ)^j < newMagnitude v:=gap.trans_le ((one_div_le_one_div_of_le (pow_pos lengthpos 70) pl).trans (lower i (bi.trans alen)))
  let g:=6*(j+1)+1
  change 1000*g ≤ a at cost
  have minret:a ≤ retainedLength v:=by unfold retainedLength;split <;> first | exact Nat.min_le_left .. | exact Nat.min_le_right ..
  have minupd:a ≤ updatedLength v:=by unfold updatedLength;split <;> first | exact Nat.min_le_left .. | exact Nat.min_le_right ..
  have fit:g<updatedLength v:=by
    have gp:0<g:=by dsimp [g];omega
    omega
  have hit:=fast i T j late legal fit high
  refine ⟨T+g,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel_left];exact cost.trans minret
  · change stageLegal x (i+1) (T+6*(j+1)+1) at hit
    rwa [show T+g=T+6*(j+1)+1 by dsimp [g];omega]
theorem no_interior_fixed_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}:
    ¬InteriorPeak f x:=by
  intro c
  obtain ⟨I,N,advance⟩:=eventual_small_increment hf c
  obtain ⟨C,need⟩:=necessary_cutoff_growth hf c
  obtain ⟨_,all_⟩:=polynomial_stage_cutoff hf c
  obtain ⟨T₀,_,start⟩:=all_ I
  let T:=max T₀ N
  have initial:stageLegal x I T:=stage_legal_later (Nat.le_max_left _ _) start
  have trace (k:ℕ):∃S, N ≤ S ∧ 1000*S ≤ 1000*T+(stage (I+k)).length ∧ stageLegal x (I+k) S:=by
    induction k with
    | zero=>exact ⟨T,Nat.le_max_right _ _,Nat.le_add_right _ _,initial⟩
    | succ k ih=>
      obtain ⟨S,late,bound,legal⟩:=ih
      obtain ⟨R,after_,cost,new_⟩:=advance (I+k) (by omega) S late legal
      have gain:=(next_retained_sum (stage (I+k))).1
      change (stage (I+(k+1))).length=(stage (I+k)).length+retainedLength (stage (I+k)) at gain
      refine ⟨R,by omega,?_,new_⟩
      omega
  let k:=1000*(T+C+3)
  obtain ⟨S,_,cap,legal⟩:=trace k
  have demand:=need S _ legal
  have len:=stage_height (I+k)
  change (stage (I+k)).length ≤ 400*(S+C+3) at demand
  have id:k=1000*(T+C+3):=rfl
  omega
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
end

section
-- FixedContactExcluded
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 Bisection Rotation.Rauzy
open scoped Topology
noncomputable section
theorem no_fixed_contact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):=by
  rintro (peak|valley)
  · exact no_interior_fixed_peak hf (lower_peak hf half fx peak)
  · exact no_interior_fixed_peak hf (reflected_peak hf half fx valley)
theorem two_iff_reversed_edge {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):twoLower f ↔ ∃n i:ℕ,reversedEdge n i:=by
  rw [←integer_row_adjacent,two_iff_contact_or_reversal hf]
  refine or_iff_right ?_
  rintro ⟨x,wx,fx,h⟩
  exact no_fixed_contact hf ⟨by linarith only [wx.1],by linarith only [wx.2]⟩ fx h
end
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- NeighborSecantBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump OMA.S_oeis_a048820 Bisection.Fourfold Set
def areaPair (n i:ℕ):ℕ:=den n i*den n (i+1)
end MinkowskiSeparation.CenterGrowth
end

section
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
end

section
-- CofinalAreaWithoutCrossing
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem cofinal_area_without_crossing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (no:∀n i:ℕ,¬reversedEdge n i)
    {x:ℝ} (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (N:ℕ):
    ∃m≥N,2^m≤areaPair m (indexAt x m):=by
  obtain ⟨a,fa,branch⟩:=canonical_exists hf
  have aw:=mem_cell.mp (seed 0 (branch 0))
  norm_num [Located] at aw
  have aseed:a∈Ioo (5/12:ℝ) (3/7):=⟨by linarith [aw.1],by linarith [aw.2]⟩
  have eq:x=a:=by
    by_contra neq
    have both:twoLower f:=(lt_or_gt_of_ne neq).elim (fun h=>⟨x,win,a,aseed,h,fx,fa⟩) (fun h=>⟨a,aseed,x,win,h,fa,fx⟩)
    obtain ⟨n,i,rev⟩:=(two_iff_reversed_edge hf).mp both
    exact no n i rev
  subst a
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  refine ⟨16+N,by omega,?_⟩
  rw [located_index hf half fx (mem_cell.mp (branch N))]
  have B:=product_large N
  rw [(shape N).1] at B
  exact B
end MinkowskiSeparation.CenterGrowth
end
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
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1.H3 := by
  intro f hf no x s fx N
  change ∀n i:ℕ,¬CoverRows.E n i at no
  simp only [CoverRows.eq_edge] at no
  obtain ⟨m,late,H⟩:=cofinal_area_without_crossing hf no s fx N
  refine ⟨m,late,?_⟩
  change _≤(CoverRows.V m _).2*(CoverRows.V m _).2
  simp only [CoverRows.eq_row]
  exact H
