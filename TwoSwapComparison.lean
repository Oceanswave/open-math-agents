import PalindromicSwapMargin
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

#print axioms two_swaps
end
end MinkowskiSeparation.Swaps.Distortion

