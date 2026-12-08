import QuarticPrimeHeight
namespace PowerfulEuclid.CongruentFilter

private def squareMask (m w x:ℕ):Bool:=w.testBit (x%m)
private theorem mask_true {m w:ℕ} (hp:0 < m) (cert:∀i:Fin m,w.testBit (i.val*i.val%m)=true)
    (z:ℕ):squareMask m w (z*z)=true:=by
  have h:=cert ⟨z%m,Nat.mod_lt _ hp⟩
  simpa only [squareMask,Nat.mul_mod_mod,Nat.mod_mul_mod] using h

def maybeSquare (x:ℕ):Bool:=
  squareMask 64 0x202021202030213 x && squareMask 63 0x402483012450293 x &&
    squareMask 65 0x1218a019866014613 x && (let w:=x.sqrt;w*w==x)

theorem square_test {x:ℕ}:maybeSquare x=true ↔ IsSquare x:=by
  constructor
  · intro hit
    exact ⟨x.sqrt,(beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2).symm⟩
  · rintro ⟨w,rfl⟩
    have a:=mask_true (w:=0x202021202030213) (show 0<64 by decide) (by decide +kernel) w
    have b:=mask_true (w:=0x402483012450293) (show 0<63 by decide) (by decide +kernel) w
    have c:=mask_true (w:=0x1218a019866014613) (show 0<65 by decide) (by decide +kernel) w
    simp [maybeSquare,a,b,c,Nat.sqrt_eq]

def lineTest (b p u:ℕ):Bool:=!maybeSquare (b*quartic u p) &&
    (2*u≥p || !maybeSquare (b*quartic u (p-u)) )

def clearLines (b p:ℕ):Bool:=(List.range (p-1)).all (fun k=>lineTest b p (k+1))

theorem clear_lines_bound {p b u v:ℕ} (prime:p.Prime) (odd:2<p) (sf:Squarefree b)
    (div:p∣b) (up:0<u) (lt:u<v) (sq:IsSquare (b*quartic u v)) (checked:clearLines b p=true):p<v:=by
  by_contra! small
  have line:=List.all_eq_true.mp checked (u-1) (List.mem_range.mpr (by omega))
  have e:u-1+1=u:=by omega
  rw [e] at line
  obtain ⟨a,d⟩:=Bool.and_eq_true_iff.mp line
  have hit:=square_test.mpr sq
  rcases small_parameter_lines prime odd sf div up lt small sq with h|h
  · subst v;change (!maybeSquare (b*quartic u p))=true at a;simp [hit] at a
  · have vi:p-u=v:=by omega
    change (decide (2*u≥p) || !maybeSquare (b*quartic u (p-u)))=true at d
    rw [vi,hit] at d
    have less:¬2*u≥p:=by omega
    simp [less] at d

#print axioms square_test
#print axioms clear_lines_bound
end PowerfulEuclid.CongruentFilter

