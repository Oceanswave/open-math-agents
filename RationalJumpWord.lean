import StrongCapture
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
def Word.Valid (w:Word) := ∀ s:Box,Reach s → Reach (w.act s)

private theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring

theorem merge_valid {u w z:Word} (hu:u.Valid) (hw:w.Valid) (eq:u.merge w=z) : z.Valid := by
  rintro s hs
  rw [←eq,composition];exact hw _ (hu _ hs)

def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
private theorem valid_unit : unit.Valid := by intro s hs;simpa [unit,Word.act] using hs
private theorem valid_lbit : lbit.Valid := by
  intro s hs;simpa [lbit,Word.act,Box.left,Nat.mul_comm] using left_reach hs
private theorem valid_rbit : rbit.Valid := by
  intro s hs;simpa [rbit,Word.act,Box.right,Nat.mul_comm] using right_reach hs

def short : ℕ→ℕ→Word
  | 0,_=>unit
  | n+1,k=>(short n (k/2)).merge (if k%2=0 then lbit else rbit)

private theorem short_valid (n k:ℕ) : (short n k).Valid := by
  induction n generalizing k with
  | zero=>exact valid_unit
  | succ n ih=>
    rw [short]
    split
    · exact merge_valid (ih _) valid_lbit rfl
    · exact merge_valid (ih _) valid_rbit rfl

def evaluate : ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n≤8 then short n k else
    let e:=n/2
    (evaluate depth (n-e) (k >>> e)).merge (evaluate depth e (k%2^e))

theorem computed {depth n k} {w:Word} (eq:evaluate depth n k=w) : w.Valid := by
  subst w
  induction depth generalizing n k with
  | zero=>exact short_valid n k
  | succ depth ih=>
    rw [evaluate]
    split
    · exact short_valid _ _
    · exact merge_valid (@ih _ _) (@ih _ _) rfl
end MinkowskiSeparation.Jump

