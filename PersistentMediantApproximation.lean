import RegisterDenominatorBalance
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

noncomputable def medPoint (n:ℕ):ℝ:=((path n).a+(path n).c:ℝ)/((path n).b+(path n).d:ℝ)
def medDen (n:ℕ):ℕ:=(path n).b+(path n).d

theorem med_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    f (medPoint n)=(2*(path n).j+1:ℝ)/2^(17+n):=by
  let s:=path n
  let h:=16+n
  obtain ⟨form,hi⟩:=shape n
  have fit:2*s.j+1 ≤ 2^(h+1):=by dsimp only [h,s];rw [pow_succ];omega
  have val:=(mesh_value hf fit).2
  have pp:point (h+1) (2*s.j+1)=medPoint n:=by
    change ((vertex (h+1) (2*s.j+1)).1:ℝ)/(vertex (h+1) (2*s.j+1)).2=_
    rw [odd_vertex]
    change (((mesh h s.j).a+(mesh h s.j).c:ℕ):ℝ)/(((mesh h s.j).b+(mesh h s.j).d:ℕ):ℝ)=_
    rw [←form];push_cast;rfl
  rw [pp] at val
  have eq:h+1=17+n:=by dsimp [h];omega
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,eq] using val

theorem mediant_error {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) :
    (2:ℝ)^(17+n)*medDen n*|f (medPoint n)-medPoint n|=|(midpoint (registers n):ℝ)|:=by
  let s:=path n
  have sc:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have scale:((2:ℤ)^(17+n))=2*s.m:=by rw [sc,show 17+n=(16+n)+1 by omega,pow_succ];push_cast;ring
  have ident:midpoint (registers n)=(2:ℤ)^(17+n)*((s.a:ℤ)+s.c)-(2*(s.j:ℤ)+1)*((s.b:ℤ)+s.d):=by
    rw [←encode_path,scale];dsimp only [s,encode,midpoint];ring
  have cast:((midpoint (registers n):ℤ):ℝ)=(2:ℝ)^(17+n)*((s.a:ℝ)+s.c)-(2*(s.j:ℝ)+1)*((s.b:ℝ)+s.d):=by exact_mod_cast ident
  have dn:0 < (s.b:ℝ)+s.d:=by
    have p:0 < s.b:=by
      have eq:=congrArg Prod.fst (encode_path n)
      change (s.b:ℤ)=(registers n).1 at eq
      exact_mod_cast (eq.trans_gt (den_positive n).1)
    positivity
  have pp:0 < (2:ℝ)^(17+n):=by positivity
  rw [med_value hf,cast]
  change (2:ℝ)^(17+n)*((s.b+s.d:ℕ):ℝ)*|(2*(s.j:ℝ)+1)/(2:ℝ)^(17+n)-((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d)|=_
  push_cast
  rw [←abs_of_nonneg (mul_pos pp dn).le,←abs_mul,abs_sub_comm ((2:ℝ)^(17+n)*_)]
  congr 1
  field_simp

theorem persistent_approximation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n k:ℕ)
    (keep:persistent (other (registers n)))
    (thin:(2:ℤ)^k*margin (registers n) < min (registers n).1 (registers n).2.1):
    (k:ℝ)*(medDen n:ℝ)^2*|f (medPoint n)-medPoint n| ≤ 1:=by
  have weights:((medDen n:ℕ):ℤ)=(registers n).1+(registers n).2.1:=by
    rw [←encode_path];dsimp [medDen,encode]
  have h:=mediant_bound n k keep thin
  rw [←weights] at h
  have realbound:(k:ℝ)*medDen n*|(midpoint (registers n):ℝ)| ≤ (2:ℝ)^(17+n):=by exact_mod_cast h
  rw [←mediant_error hf] at realbound
  have pp:0 < (2:ℝ)^(17+n):=by positivity
  apply le_of_mul_le_mul_right (a:=(2:ℝ)^(17+n)) _ pp
  nlinarith only [realbound]
#print axioms mediant_error
#print axioms persistent_approximation
end MinkowskiSeparation.Bisection

