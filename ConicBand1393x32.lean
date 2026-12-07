import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve22369a0 : Chart := ⟨22369,3162420,1091753,71755512428380,119155400091,127530872682050850,-26345534674311,-43748732585,-143413,6715148155831355316869,187285,-8769403905956052662728,724758,33,33⟩
private def box22369a0 := curve22369a0.asBox
private theorem pass22369a0 : window curve22369a0 box22369a0 qs29 0 34=true := by decide +kernel
private theorem no22369a0 {u v:ℤ} : ¬ Parameters curve22369a0 u v := by
  apply misses (b:=box22369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22369a0
private def shape22369o0 : Shape 22369:=primeShape curve22369a0 (by
  constructor
  · change Nat.Prime 22369;norm_num
  · decide +kernel) no22369a0
theorem viaConic22369 : PowerfulEuclid.Cube.Primitive.SquareGoal 22369:=squareGoal (by decide +kernel) (clearNorm 22369 22369 (by norm_num) (by decide) (by decide) [shape22369o0] (by decide +kernel))
private def curve22433a0 : Chart := ⟨22433,3006916,1499209,26845,5632,40227286,-3103,-651,1,-4649852,3,-13949555,723207,42,35⟩
private def box22433a0 := curve22433a0.asBox
private theorem pass22433a0 : window curve22433a0 box22433a0 qs29 0 36=true := by decide +kernel
private theorem no22433a0 {u v:ℤ} : ¬ Parameters curve22433a0 u v := by
  apply misses (b:=box22433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22433a0
private def shape22433o0 : Shape 22433:=primeShape curve22433a0 (by
  constructor
  · change Nat.Prime 22433;norm_num
  · decide +kernel) no22433a0
theorem viaConic22433 : PowerfulEuclid.Cube.Primitive.SquareGoal 22433:=squareGoal (by decide +kernel) (clearNorm 22433 22433 (by norm_num) (by decide) (by decide) [shape22433o0] (by decide +kernel))
private def curve22481a0 : Chart := ⟨22481,2977585,1579804,1997001122122369,947644489518480,1794797260627979335,-320760713079182,-152211793391711,-572781,165122730935197117569023,-478000,137799028576409172437621,722048,58,42⟩
private def box22481a0 := curve22481a0.asBox
private theorem pass22481a0 : window curve22481a0 box22481a0 qs29 0 43=true := by decide +kernel
private theorem no22481a0 {u v:ℤ} : ¬ Parameters curve22481a0 u v := by
  apply misses (b:=box22481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22481a0
private def shape22481o0 : Shape 22481:=primeShape curve22481a0 (by
  constructor
  · change Nat.Prime 22481;norm_num
  · decide +kernel) no22481a0
theorem viaConic22481 : PowerfulEuclid.Cube.Primitive.SquareGoal 22481:=squareGoal (by decide +kernel) (clearNorm 22481 22481 (by norm_num) (by decide) (by decide) [shape22481o0] (by decide +kernel))
private def curve22721a0 : Chart := ⟨22721,3332095,791656,100409275799918360,17112722258627639,172910098007329683305,41514977084054681,7075384886037556,549365,39274648948316337521930094,9461179,676389074408057699197067605,716321,44,25⟩
private def box22721a0 := curve22721a0.asBox
private theorem pass22721a0 : window curve22721a0 box22721a0 qs29 0 26=true := by decide +kernel
private theorem no22721a0 {u v:ℤ} : ¬ Parameters curve22721a0 u v := by
  apply misses (b:=box22721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22721a0
private def shape22721o0 : Shape 22721:=primeShape curve22721a0 (by
  constructor
  · change Nat.Prime 22721;norm_num
  · decide +kernel) no22721a0
theorem viaConic22721 : PowerfulEuclid.Cube.Primitive.SquareGoal 22721:=squareGoal (by decide +kernel) (clearNorm 22721 22721 (by norm_num) (by decide) (by decide) [shape22721o0] (by decide +kernel))
private def curve22769a0 : Chart := ⟨22769,2830700,1947103,1307297,113228,2055484498,-601104,-52063,2,-1890251341,33,-31189147127,715188,48,26⟩
private def box22769a0 := curve22769a0.asBox
private theorem pass22769a0 : window curve22769a0 box22769a0 qs29 0 27=true := by decide +kernel
private theorem no22769a0 {u v:ℤ} : ¬ Parameters curve22769a0 u v := by
  apply misses (b:=box22769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22769a0
private def shape22769o0 : Shape 22769:=primeShape curve22769a0 (by
  constructor
  · change Nat.Prime 22769;norm_num
  · decide +kernel) no22769a0
theorem viaConic22769 : PowerfulEuclid.Cube.Primitive.SquareGoal 22769:=squareGoal (by decide +kernel) (clearNorm 22769 22769 (by norm_num) (by decide) (by decide) [shape22769o0] (by decide +kernel))
private def ws : Array ℕ:=#[31,3,13,7,3,0,5,3,29,0,3,5,0,3,47,13,3,7,107,3,23,5,3,139,7,3,5,0,3,61,0,3]
private def accepted : List ℕ:=[22369,22433,22481,22721,22769]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1393+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1393 {b : ℕ} (lo : 22289≤b) (hi : b<22801) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1393,by omega⟩
  have eq : 16*(1393+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic22369
  · exact viaConic22433
  · exact viaConic22481
  · exact viaConic22721
  · exact viaConic22769
#print axioms conicRange1393
end PrimeQuartic191889.AllSmall
