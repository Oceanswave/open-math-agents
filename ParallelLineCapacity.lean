import ThreeQuarters
namespace MinkowskiProjective.Bounds.Eight
open Set Finset MinkowskiLocalSlopes.Mesh
noncomputable def form (v:Four ℝ) (N j a b:ℕ):ℝ:=
  N*(((b:ℝ)-a)*v.a+a*v.b)-j*(((b:ℝ)-a)*v.c+a*v.d)
private theorem scalar (v:Four ℝ) (k:ℝ) (N j a b:ℕ) :
    form (v.map (fun z=>k*z)) N j a b=k*form v N j a b:=by unfold form Four.map;ring
private theorem castdot (z:Four ℤ) (N j a b:ℕ) :
    (dot (covector N j a b) z:ℝ)=form (castFour z) N j a b:=by
  simp only [dot,covector,form,castFour,Four.map,Int.cast_add,Int.cast_mul,Int.cast_neg,
    Int.cast_sub,Int.cast_natCast]
  ring
private theorem between_forms {R:Region} {v:Four ℝ} (inside_:Contains R v) (N j a b:ℕ) (ab:a≤b) :
    form (castFour (bottomZ R)) N j a b ≤ form v N j a b ∧
    form v N j a b ≤ form (castFour (topZ R)) N j a b:=by
  obtain ⟨⟨al,bl,cl,dl⟩,⟨ah,bh,ch,dh⟩⟩:=inside_
  have pos:0≤(b:ℝ)-a:=sub_nonneg.mpr (by exact_mod_cast ab)
  have mon {l r x y:ℝ} (h:l≤r) (g:x≤y) : ((b:ℝ)-a)*l+a*x≤((b:ℝ)-a)*r+a*y:=
    add_le_add (mul_le_mul_of_nonneg_left h pos) (mul_le_mul_of_nonneg_left g (by positivity))
  constructor
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (mon al bl) (by positivity))
      (mul_le_mul_of_nonneg_left (mon ch dh) (by positivity))
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (mon ah bh) (by positivity))
      (mul_le_mul_of_nonneg_left (mon cl dl) (by positivity))

private theorem admissible {i:ℕ} (h:i<257) : (vertex 8 i).1≤(vertex 8 i).2 := by
  exact (by decide +kernel : ∀ t:Fin 257,(vertex 8 t.val).1≤(vertex 8 t.val).2) ⟨i,h⟩

theorem arbitrary_capacity (Q:Finset ℕ) (v0:Four ℝ) (pc:0<v0.c) (pd:0<v0.d)
    (data_:∀ i∈Q,i<256 ∧
        0≤form v0 256 i (vertex 8 (i+1)).1 (vertex 8 (i+1)).2 ∧
        form v0 256 (i+1) (vertex 8 i).1 (vertex 8 i).2≤0) : Q.card≤64:=by
  classical
  obtain ⟨A,B,P,Q0⟩:=v0
  let S:ℝ:=268435456
  have sp:0<S:=by norm_num [S]
  let m:=max (max |A| |B|) (max P Q0)
  have a : |A| ≤ m:=(le_max_left ..).trans (le_max_left ..)
  have b : |B| ≤ m:=(le_max_right ..).trans (le_max_left ..)
  have p : P ≤ m:=(le_max_left ..).trans (le_max_right ..)
  have q : Q0 ≤ m:=(le_max_right ..).trans (le_max_right ..)
  have mp : 0 < m:=pc.trans_le p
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
  let v:Four ℝ:=⟨k*A,k*B,k*P,k*Q0⟩
  have base:between ⟨-S,-S,0,0⟩ v ⟨S,S,S,S⟩:=
    ⟨⟨ea.1,eb.1,(mul_pos kp pc).le,(mul_pos kp pd).le⟩,⟨ea.2,eb.2,scale p,scale q⟩⟩
  have faces:v.a= -S ∨ v.a=S ∨ v.b= -S ∨ v.b=S ∨ v.c=S ∨ v.d=S:=by
    change k*A= -S ∨ k*A=S ∨ k*B= -S ∨ k*B=S ∨ k*P=S ∨ k*Q0=S
    have ch : m=|A| ∨ m=|B| ∨ m=P ∨ m=Q0:=by
      rcases max_choice (max |A| |B|) (max P Q0) with e|e
      · rcases max_choice |A| |B| with d|d <;> simp_all [m]
      · rcases max_choice P Q0 with d|d <;> simp_all [m]
    rcases ch with e|e|e|e
    · rcases le_total 0 A with h|h
      · rw [e,abs_of_nonneg h] at eq;tauto
      · rw [e,abs_of_nonpos h,mul_neg] at eq;left;linarith
    · rcases le_total 0 B with h|h
      · rw [e,abs_of_nonneg h] at eq;tauto
      · rw [e,abs_of_nonpos h,mul_neg] at eq;right;right;left;linarith
    · rw [e] at eq;tauto
    · rw [e] at eq;tauto

  have full : ∀ i∈Q,i∈List.range 256:=fun i h=>List.mem_range.mpr (data_ i h).1
  have valid : SoundFor ws Q v:=by
    intro R inside_ i mem
    obtain ⟨hi,low,up⟩:=data_ i mem
    let z:Four ℝ:=⟨A,B,P,Q0⟩
    have mult (j a b:ℕ) : form v 256 j a b=k*form z 256 j a b:=scalar z k 256 j a b
    rw [exact_table ⟨i,hi⟩]
    simp only [passes,window,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · right
      apply decide_eq_true
      apply (Int.cast_nonneg_iff (R:=ℝ)).mp
      rw [castdot]
      apply le_trans _ (between_forms inside_ 256 i _ _ (admissible (by omega : i+1<257))).2
      rw [mult];exact mul_nonneg kp.le low
    · left
      apply decide_eq_true
      apply (Int.cast_nonpos (R:=ℝ)).mp
      rw [castdot]
      apply le_trans (between_forms inside_ 256 (i+1) _ _ (admissible (by omega : i<257))).1
      rw [mult];exact mul_nonpos_of_nonneg_of_nonpos kp.le up
  dsimp only [S] at base faces
  rcases faces with e|e|e|e|e|e
  · apply leaf0 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply joint0 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply leaf3 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply joint622 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply joint1636 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
  · apply joint1831 Q v valid _ full
    simp only [Contains,between,Below,castFour,Four.map] at base ⊢
    norm_num at base ⊢
    rcases base with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
    and_intros <;> linarith
#print axioms arbitrary_capacity
end MinkowskiProjective.Bounds.Eight
