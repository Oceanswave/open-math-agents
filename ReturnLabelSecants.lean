import RauzySuffixOrder
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Set

theorem secant_excludes_labels {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {x:ℝ} (xp:0≤x) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ)) (det:k*(m:ℤ)+1=a*(L:ℤ))
    {H:ℕ→ℤ} (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (bit x)) b t)
    {i j:ℕ} {s:Box} {w:Word} {z u:ℝ} (zp:0≤z) (up:0≤u)
    (bp:0<s.b) (bm:0<s.m) (cp:0<(w.act s).b) (wp:0<w.m)
    (one:SecantSupport (ordinate f) s z) (two:SecantSupport (ordinate f) (w.act s) u)
    (left:ordinate f z=suffixValue x i) (right:ordinate f u=suffixValue x j):
    (((w.m:ℝ)<(weight (w.act s) z/weight s z)^2) →
      ((w.m:ℝ)<(weight (w.act s) u/weight s u)^2) → ¬(H i=k-1 ∧ H j=k)) ∧
    (((weight (w.act s) z/weight s z)^2<(w.m:ℝ)) →
      ((weight (w.act s) u/weight s u)^2<(w.m:ℝ)) → ¬(H i=k ∧ H j=k-1)):=by
  obtain ⟨expand,contract⟩:=forbidden_first_last xp kp kl det read_ i j
  constructor
  · intro a b
    apply expand
    rw [←left,←right]
    exact ordinate_increasing hf zp up (order_of_expansion zp up bp bm cp wp one two a b)
  · intro a b
    apply contract
    rw [←left,←right]
    exact ordinate_increasing hf up zp (order_of_contraction zp up bp bm cp wp one two a b)

private theorem shift_blocks (s:ℕ→Bool) (T b q:ℕ):block (fun j=>s (T+j)) b q=block s (T+b) q:=by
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

theorem contact_return_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃C:ℕ,∀(T:ℕ) (α:ℝ) (v:FareyBracket α),Irrational α →
      shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
      ∃H:ℕ→ℤ,Walk (v.a+v.b) (v.m+v.n:ℕ) H ∧
      (∀b t:ℕ,t<v.m+v.n → profile (v.a+v.b) (v.m+v.n:ℕ) (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t) ∧
      ∀b q N:ℕ,0<q → q<v.m+v.n → (∀i≤N,H (b+i*q)=H b) → (N+1)*q<T+b+2*q+C:=by
  obtain ⟨C,lim⟩:=shifted_return_cutoff half.1.le (tangent_badly_approximable hf half fx contact)
  refine ⟨C,fun T α v irr legal=>?_⟩
  obtain ⟨H,walk,read_⟩:=legal_walk v irr legal
  exact ⟨H,walk,read_,lim T H (v.m+v.n) (v.a+v.b) read_⟩

#print axioms secant_excludes_labels
#print axioms shifted_return_cutoff
#print axioms contact_return_cutoff
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

