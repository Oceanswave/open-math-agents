import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve125777a0 : Chart := ⟨125777,44057167,6981388,311020697143864096,79097365613171619,1908581771104336499381,103581959790996213,26342491736900488,5129316,3260356274599309410948088249,-3480181,-2212113654158039634349439323,198484,12,7⟩
private def box125777a0 := curve125777a0.asBox
private theorem pass125777a0 : window curve125777a0 box125777a0 qs29 0 8=true := by decide +kernel
private theorem no125777a0 {u v:ℤ} : ¬ Parameters curve125777a0 u v := by
  apply misses (b:=box125777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125777a0
private def shape125777o0 : Shape 125777:=primeShape curve125777a0 (by
  constructor
  · change Nat.Prime 125777;norm_num
  · decide +kernel) no125777a0
theorem viaConic125777 : PowerfulEuclid.Cube.Primitive.SquareGoal 125777:=squareGoal (by decide +kernel) (clearNorm 125777 125777 (by norm_num) (by decide) (by decide) [shape125777o0] (by decide +kernel))
private def shape125809o0 : Shape 125809:=badShape 125809 97 10295360 43420023 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape125809o1 : Shape 125809:=badShape 125809 97 17354152 41111145 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic125809 : PowerfulEuclid.Cube.Primitive.SquareGoal 125809:=squareGoal (by decide +kernel) (clearNorm 125809 97 (by norm_num) (by decide) (by decide) [shape125809o0,shape125809o1] (by decide +kernel))
private def curve125921a0 : Chart := ⟨125921,36575044,25668695,1114113806887938985,13780946241062,6737801539955644511408,-4491797064250113,-55560943133,-3776886,102598889914261524780035611,18282065,-496631239158495549780353906,198314,18,4⟩
private def box125921a0 := curve125921a0.asBox
private theorem pass125921a0 : window curve125921a0 box125921a0 qs29 0 5=true := by decide +kernel
private theorem no125921a0 {u v:ℤ} : ¬ Parameters curve125921a0 u v := by
  apply misses (b:=box125921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125921a0
private def shape125921o0 : Shape 125921:=primeShape curve125921a0 (by
  constructor
  · change Nat.Prime 125921;norm_num
  · decide +kernel) no125921a0
theorem viaConic125921 : PowerfulEuclid.Cube.Primitive.SquareGoal 125921:=squareGoal (by decide +kernel) (clearNorm 125921 125921 (by norm_num) (by decide) (by decide) [shape125921o0] (by decide +kernel))
private def curve126001a0 : Chart := ⟨126001,42615935,13575924,186167703143268,436445556185,1214407857237760415,35082377413555,82245993607,-31323,-7168240942829549086948,-224750,-51433839411963769667387,198220,12,6⟩
private def box126001a0 := curve126001a0.asBox
private theorem pass126001a0 : window curve126001a0 box126001a0 qs29 0 7=true := by decide +kernel
private theorem no126001a0 {u v:ℤ} : ¬ Parameters curve126001a0 u v := by
  apply misses (b:=box126001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126001a0
private def shape126001o0 : Shape 126001:=primeShape curve126001a0 (by
  constructor
  · change Nat.Prime 126001;norm_num
  · decide +kernel) no126001a0
theorem viaConic126001 : PowerfulEuclid.Cube.Primitive.SquareGoal 126001:=squareGoal (by decide +kernel) (clearNorm 126001 126001 (by norm_num) (by decide) (by decide) [shape126001o0] (by decide +kernel))
private def curve126097a0 : Chart := ⟨126097,43827732,9172207,12163166636339,447230281914,79846318874491416,2328928784864,85632920123,-34796,-531978123259166585057,23947,366113349743857403505,198106,9,7⟩
private def box126097a0 := curve126097a0.asBox
private theorem pass126097a0 : window curve126097a0 box126097a0 qs29 0 8=true := by decide +kernel
private theorem no126097a0 {u v:ℤ} : ¬ Parameters curve126097a0 u v := by
  apply misses (b:=box126097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126097a0
private def shape126097o0 : Shape 126097:=primeShape curve126097a0 (by
  constructor
  · change Nat.Prime 126097;norm_num
  · decide +kernel) no126097a0
theorem viaConic126097 : PowerfulEuclid.Cube.Primitive.SquareGoal 126097:=squareGoal (by decide +kernel) (clearNorm 126097 126097 (by norm_num) (by decide) (by decide) [shape126097o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,59,3,19,0,3,0,5,3,127,11,3,5,0,3,31,103,3,0,23,3,7,5,3,0,13,3,5,7,3,53,61]
private def accepted : List ℕ:=[125777,125809,125921,126001,126097]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7857+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7857 {b : ℕ} (lo : 125713≤b) (hi : b<126225) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7857,by omega⟩
  have eq : 16*(7857+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic125777
  · exact viaConic125809
  · exact viaConic125921
  · exact viaConic126001
  · exact viaConic126097
#print axioms conicRange7857
end PrimeQuartic191889.AllSmall
