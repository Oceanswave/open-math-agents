import SignedBisectionRegisters
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))

@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl

theorem cell_ne (n i j:ℕ) {x:ℝ} (nd:∀ k a:ℕ,x≠(a:ℝ)/2^k)
    (a:x∈cell n i) (b:x∈cell n j) : i=j:=by
  obtain ⟨l,r⟩:=mem_cell.mp a
  obtain ⟨u,v⟩:=mem_cell.mp b
  have strict (s t:ℕ) (sm:s < t) (R:(2:ℝ)^n*x ≤ (s:ℝ)+1) (L:(t:ℝ) ≤ (2:ℝ)^n*x) : False:=by
    have step:(s:ℝ)+1 ≤ t:=by exact_mod_cast (show s+1 ≤ t from sm)
    apply nd n t
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm];linarith only [R,L,step]
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (strict i j lt r u).elim
  · exact eq
  · exact (strict j i gt v l).elim

private theorem possible_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i:ℕ) (hit:x∈cell n i):possible (encode (mesh n i)):=by
  obtain ⟨j,_,c,live⟩:=fixed_live hf win fx n
  have eq:=cell_ne n i j (Orbit.no_left_dyadic hf (unit win) fx) hit c
  rw [eq]
  exact (possible_iff _).mpr ⟨live.2.1,by simpa only [Nat.mul_comm (mesh n j).m] using live.2.2⟩

theorem survives_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i t:ℕ) (hit:x∈cell n i) :
    extinct t (encode (mesh n i))=false:=by
  induction t generalizing n i with
  | zero=>simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true]
  | succ t ih=>
    simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true,Bool.false_or]
    rw [←children n i] at hit
    rcases hit with l|r
    · rw [←encode_left,←mesh_left,ih _ _ l];rfl
    · rw [←encode_right,←mesh_right,ih _ _ r,Bool.and_false]

private theorem touch_of_sub {n i:ℕ} (sub:cell n i⊆cell 16 27549) : Touch (mesh n i):=by
  have h:(i:ℝ)/2^n∈cell n i:=⟨le_rfl,by gcongr;linarith⟩
  obtain ⟨a,b⟩:=(overlap_iff n i 16 27549).mpr ⟨_,h,sub h⟩
  unfold Touch
  change 27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n
  constructor
  · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm (i+1)] using b
  · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm i] using a

private theorem complete_extinction {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k j:ℕ}
    (seeded:cell k j⊆cell 16 27549) (size:j < 2^k) (none:∀ x∈cell k j,f x≠x) :
    ∃ t:ℕ,extinct t (encode (mesh k j))=true:=by
  let K:=cell k j
  have dom:K⊆Icc (0:ℝ) 1:=by
    intro x hx
    obtain ⟨l,r⟩:=unit (seeded hx)
    exact ⟨l.le,by linarith⟩
  obtain ⟨N,all⟩:=compact_pruning hf (K:=K) isCompact_Icc dom none
  have stop (t n i:ℕ) (hi:i < 2^n) (sub:cell n i⊆K) (late:N ≤ n+t):
      extinct t (encode (mesh n i))=true:=by
    induction t generalizing n i with
    | zero=>
      have neg:¬possible (encode (mesh n i)):=by
        intro pos
        have h:(i:ℝ)/2^n∈cell n i:=⟨le_rfl,by gcongr;linarith⟩
        obtain ⟨l,r⟩:=(possible_iff _).mp pos
        exact all n (by omega) i hi ⟨_,sub h,h⟩ ⟨touch_of_sub (sub.trans seeded),l,by simpa only [Nat.mul_comm (mesh n i).m] using r⟩
      simp [neg]
    | succ t ih=>
      have left_sub:cell (n+1) (2*i)⊆K:=fun x hx=>sub (children n i ▸ Or.inl hx)
      have right_sub:cell (n+1) (2*i+1)⊆K:=fun x hx=>sub (children n i ▸ Or.inr hx)
      have hl:=ih (n+1) (2*i) (by rw [pow_succ];omega) left_sub (by omega)
      have hr:=ih (n+1) (2*i+1) (by rw [pow_succ];omega) right_sub (by omega)
      rw [mesh_left,encode_left] at hl
      rw [mesh_right,encode_right] at hr
      simp [hl,hr]
  exact ⟨N,stop N k j size (fun _ h=>h) (by omega)⟩

theorem sibling_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ t:ℕ,extinct t (other (registers n))=true) ↔ ∀ x∈discarded n,f x≠x:=by
  obtain ⟨shape,sz⟩:=sibling_shape n
  rw [←encode_sibling,shape]
  constructor
  · rintro ⟨t,dead⟩ x hx fx
    have h:=survives_fixed hf (discarded_seed n hx) fx _ _ t hx
    simp only [dead] at h
    contradiction
  · exact complete_extinction hf (discarded_seed n) sz

theorem exact_register_criterion {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    (∀ x∈cell 16 27549,∀ y∈cell 16 27549,f x=x → f y=y → x=y) ↔
      ∀ n:ℕ,∃ t:ℕ,extinct t (other (registers n))=true:=by
  rw [uniqueness_iff_clear hf]
  apply forall_congr'
  intro n
  exact (clear_iff hf (discarded_seed n)).trans (sibling_test hf n).symm
#print axioms survives_fixed
#print axioms exact_register_criterion
end MinkowskiSeparation.Bisection

