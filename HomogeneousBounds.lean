import PositiveProjective
namespace MinkowskiProjective.Bounds
open Set OMA.S_oeis_a048820
def line (a b u : ℝ) := (1-u)*a+u*b
def delta (v : Four ℝ) (t u : ℝ) := line v.a v.b u-t*line v.c v.d u
def onGraph (v : Four ℝ) (u y : ℝ) := y*line v.c v.d u=line v.a v.b u
def between (l v h : Four ℝ) := Below l v ∧ Below v h
def top (l h : Four ℝ) : Four ℝ:=⟨h.a,h.b,l.c,l.d⟩
def bottom (l h : Four ℝ) : Four ℝ:=⟨l.a,l.b,h.c,h.d⟩
private theorem line_mono {a b c d u : ℝ} (hu : u∈Icc (0:ℝ) 1) (ac : a ≤ c) (bd : b ≤ d) :
    line a b u ≤ line c d u:=add_le_add (mul_le_mul_of_nonneg_left ac (by linarith [hu.2])) (mul_le_mul_of_nonneg_left bd hu.1)
private theorem line_pos {a b u : ℝ} (hu : u∈Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ line a b u:=add_nonneg (mul_nonneg (by linarith [hu.2]) ha) (mul_nonneg hu.1 hb)
private theorem somewhere {v : Four ℝ} {y u l h : ℝ} (a : l ≤ u) (b : u ≤ h) :
    (0 ≤ delta v y u → 0 ≤ delta v y l ∨ 0 ≤ delta v y h) ∧
    (delta v y u ≤ 0 → delta v y l ≤ 0 ∨ delta v y h ≤ 0) := by
  let m:=v.b-v.a-y*(v.d-v.c)
  have id (z : ℝ) : delta v y z=v.a-y*v.c+m*z:=by unfold delta line m;ring
  rw [id,id,id]
  by_cases p : 0 ≤ m
  · have x:=mul_le_mul_of_nonneg_left a p
    have z:=mul_le_mul_of_nonneg_left b p
    exact ⟨fun e=>Or.inr (by linarith),fun e=>Or.inl (by linarith)⟩
  · have x:=mul_le_mul_of_nonpos_left a (le_of_not_ge p)
    have z:=mul_le_mul_of_nonpos_left b (le_of_not_ge p)
    exact ⟨fun e=>Or.inl (by linarith),fun e=>Or.inr (by linarith)⟩

theorem corners {v l h : Four ℝ} {u y x0 x1 y0 y1 : ℝ} (bounds : between l v h)
    (pc : 0 ≤ v.c) (pd : 0 ≤ v.d) (hu : u∈Icc (0:ℝ) 1) (hit : onGraph v u y)
    (xl : x0 ≤ u) (xr : u ≤ x1) (yl : y0 ≤ y) (yr : y ≤ y1) (nonneg : 0 ≤ y0) :
    (0 ≤ delta (top l h) y0 x0 ∨ 0 ≤ delta (top l h) y0 x1) ∧
    (delta (bottom l h) y1 x0 ≤ 0 ∨ delta (bottom l h) y1 x1 ≤ 0) := by
  obtain ⟨⟨al,bl,cl,dl⟩,⟨ah,bh,ch,dh⟩⟩:=bounds
  have positive:=line_pos hu pc pd
  have xh:=line_mono hu ah bh
  have xb:=line_mono hu al bl
  have dh':=line_mono hu ch dh
  have dl':=line_mono hu cl dl
  unfold onGraph at hit
  constructor
  · apply (somewhere xl xr).1
    change 0 ≤ line h.a h.b u-y0*line l.c l.d u
    linarith only [mul_le_mul_of_nonneg_left dl' nonneg,mul_le_mul_of_nonneg_right yl positive,hit,xh]
  · apply (somewhere xl xr).2
    change line l.a l.b u-y1*line h.c h.d u ≤ 0
    linarith only [mul_le_mul_of_nonneg_left dh' (nonneg.trans (yl.trans yr)),mul_le_mul_of_nonneg_right yr positive,hit,xb]

theorem normalized {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j w : ℕ) (S : ℝ) (sp : 0<S) :
    ∃ v : Four ℝ,(between ⟨-S,-S,0,0⟩ v ⟨S,S,S,S⟩) ∧
      (v.a= -S ∨ v.a=S ∨ v.b= -S ∨ v.b=S ∨ v.c=S ∨ v.d=S) ∧
      ∀ i<2^w,Occupied f n j w i → ∃ u y : ℝ,
        u∈Icc (0:ℝ) 1 ∧ MinkowskiLocalSlopes.Mesh.point w i ≤ u ∧ u ≤ MinkowskiLocalSlopes.Mesh.point w (i+1) ∧
        (i:ℝ)/2^w ≤ y ∧ y ≤ (i+1:ℝ)/2^w ∧ onGraph v u y := by
  obtain ⟨A,B,P,Q,pp,qp,all⟩:=positive_transform hf n j w
  let m:=max (max |A| |B|) (max P Q)
  have a : |A| ≤ m:=(le_max_left ..).trans (le_max_left ..)
  have b : |B| ≤ m:=(le_max_right ..).trans (le_max_left ..)
  have p : P ≤ m:=(le_max_left ..).trans (le_max_right ..)
  have q : Q ≤ m:=(le_max_right ..).trans (le_max_right ..)
  have mp : 0 < m:=pp.trans_le p
  let k:=S/m
  have kp : 0<k:=div_pos sp mp
  have eq : k*m=S:=div_mul_cancel₀ _ mp.ne'
  have scale {u : ℝ} (h : u ≤ m) : k*u ≤ S:=eq ▸ mul_le_mul_of_nonneg_left h kp.le
  have bound {u : ℝ} (h : |u| ≤ m) : -S ≤ k*u ∧ k*u ≤ S:=by
    have z:=abs_le.mp h
    have l:=mul_le_mul_of_nonneg_left z.1 kp.le
    rw [mul_neg,eq] at l
    exact ⟨l,scale z.2⟩
  have ea:=bound a
  have eb:=bound b
  refine ⟨⟨k*A,k*B,k*P,k*Q⟩,⟨⟨ea.1,eb.1,(mul_pos kp pp).le,(mul_pos kp qp).le⟩,⟨ea.2,eb.2,scale p,scale q⟩⟩,?_,?_⟩
  · change k*A= -S ∨ k*A=S ∨ k*B= -S ∨ k*B=S ∨ k*P=S ∨ k*Q=S
    have ch : m=|A| ∨ m=|B| ∨ m=P ∨ m=Q:=by
      rcases max_choice (max |A| |B|) (max P Q) with e|e
      · rcases max_choice |A| |B| with d|d <;> simp_all [m]
      · rcases max_choice P Q with d|d <;> simp_all [m]
    rcases ch with e|e|e|e
    · rcases le_total 0 A with h|h
      · rw [e,abs_of_nonneg h] at eq;tauto
      · rw [e,abs_of_nonpos h,mul_neg] at eq;left;linarith
    · rcases le_total 0 B with h|h
      · rw [e,abs_of_nonneg h] at eq;tauto
      · rw [e,abs_of_nonpos h,mul_neg] at eq;right;right;left;linarith
    · rw [e] at eq;tauto
    · rw [e] at eq;tauto
  · intro i hi hit
    obtain ⟨u,y,hu,l,h,a,b,relation⟩:=all i hi hit
    refine ⟨u,y,hu,l,h,a,b,?_⟩
    change y*line (k*P) (k*Q) u=line (k*A) (k*B) u
    unfold line
    linear_combination k*relation
#print axioms normalized
end MinkowskiProjective.Bounds

