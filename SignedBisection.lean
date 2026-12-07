import CompactCellExclusion
import OrbitBracket
open private MinkowskiLocalSlopes.Mesh.Orbit.between from OrbitBracket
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
theorem discarded_seed (n:ℕ) : discarded n⊆cell 16 27549:=
  fun _ hz=>seed n (split_union n ▸ Or.inr hz)

theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem bracket_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) :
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
#print axioms canonical_exists
end MinkowskiSeparation.Bisection

