import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve88337a0 : Chart := ⟨88337,26244857,733952,13652049907246976116371619,138258590377525694417429,69915690910978699800215565356,3925817466106504351925417,39757984524743780953226,4394958970,88361222203195912894387190818747228879,-63622397709,-1279136587949773642826527495000848558293,258714,12,8⟩
private def box88337a0 := curve88337a0.asBox
private theorem pass88337a0 : window curve88337a0 box88337a0 qs29 0 9=true := by decide +kernel
private theorem no88337a0 {u v:ℤ} : ¬ Parameters curve88337a0 u v := by
  apply misses (b:=box88337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88337a0
private def shape88337o0 : Shape 88337:=primeShape curve88337a0 (by
  constructor
  · change Nat.Prime 88337;norm_num
  · decide +kernel) no88337a0
theorem viaConic88337 : PowerfulEuclid.Cube.Primitive.SquareGoal 88337:=squareGoal (by decide +kernel) (clearNorm 88337 88337 (by norm_num) (by decide) (by decide) [shape88337o0] (by decide +kernel))
private def curve88513a0 : Chart := ⟨88513,14394951,22050964,3446623273283408756564,50140300035551625,13076431202214228647205339,-742393337931328316593,-10800085114266166,100628657,-283433486819984183603057138051638,1294033474,-3644810837509213163134213998040923,258328,26,7⟩
private def box88513a0 := curve88513a0.asBox
private theorem pass88513a0 : window curve88513a0 box88513a0 qs29 0 8=true := by decide +kernel
private theorem no88513a0 {u v:ℤ} : ¬ Parameters curve88513a0 u v := by
  apply misses (b:=box88513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88513a0
private def shape88513o0 : Shape 88513:=primeShape curve88513a0 (by
  constructor
  · change Nat.Prime 88513;norm_num
  · decide +kernel) no88513a0
theorem viaConic88513 : PowerfulEuclid.Cube.Primitive.SquareGoal 88513:=squareGoal (by decide +kernel) (clearNorm 88513 88513 (by norm_num) (by decide) (by decide) [shape88513o0] (by decide +kernel))
private def curve88609a0 : Chart := ⟨88609,25841673,5284540,275663,16848,1381046355,67525,4127,-4,-1353176235,5,1691470294,258119,17,7⟩
private def box88609a0 := curve88609a0.asBox
private theorem pass88609a0 : window curve88609a0 box88609a0 qs29 0 8=true := by decide +kernel
private theorem no88609a0 {u v:ℤ} : ¬ Parameters curve88609a0 u v := by
  apply misses (b:=box88609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88609a0
private def shape88609o0 : Shape 88609:=primeShape curve88609a0 (by
  constructor
  · change Nat.Prime 88609;norm_num
  · decide +kernel) no88609a0
theorem viaConic88609 : PowerfulEuclid.Cube.Primitive.SquareGoal 88609:=squareGoal (by decide +kernel) (clearNorm 88609 88609 (by norm_num) (by decide) (by decide) [shape88609o0] (by decide +kernel))
private def curve88657a0 : Chart := ⟨88657,23161528,12664647,12588552096739273921889,742782107361946133196,58487808604714088461885348,2787822742067865492710,164494283011395657449,987445161,12789916543927905056869918917697625,853118780,11050049591824968971692288080153059,258014,17,8⟩
private def box88657a0 := curve88657a0.asBox
private theorem pass88657a0 : window curve88657a0 box88657a0 qs29 0 9=true := by decide +kernel
private theorem no88657a0 {u v:ℤ} : ¬ Parameters curve88657a0 u v := by
  apply misses (b:=box88657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88657a0
private def shape88657o0 : Shape 88657:=primeShape curve88657a0 (by
  constructor
  · change Nat.Prime 88657;norm_num
  · decide +kernel) no88657a0
theorem viaConic88657 : PowerfulEuclid.Cube.Primitive.SquareGoal 88657:=squareGoal (by decide +kernel) (clearNorm 88657 88657 (by norm_num) (by decide) (by decide) [shape88657o0] (by decide +kernel))
private def curve88721a0 : Chart := ⟨88721,26136344,3905305,38522496585991419,134208727786276,196837576224993018640,13552065291867818,47214111308651,1366978,94658712653406276261436683,3163851,219086234516716509377636444,257874,15,7⟩
private def box88721a0 := curve88721a0.asBox
private theorem pass88721a0 : window curve88721a0 box88721a0 qs29 0 8=true := by decide +kernel
private theorem no88721a0 {u v:ℤ} : ¬ Parameters curve88721a0 u v := by
  apply misses (b:=box88721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88721a0
private def shape88721o0 : Shape 88721:=primeShape curve88721a0 (by
  constructor
  · change Nat.Prime 88721;norm_num
  · decide +kernel) no88721a0
theorem viaConic88721 : PowerfulEuclid.Cube.Primitive.SquareGoal 88721:=squareGoal (by decide +kernel) (clearNorm 88721 88721 (by norm_num) (by decide) (by decide) [shape88721o0] (by decide +kernel))
private def curve88801a0 : Chart := ⟨88801,21064599,16016660,9129676264921457635,1223758403136758583,36963715827472570810608,2662442382528562443,356878616934705802,-9362520,-100923713346374551267196413381,36496021,393410530678414133899118710975,257700,13,13⟩
private def box88801a0 := curve88801a0.asBox
private theorem pass88801a0 : window curve88801a0 box88801a0 qs29 0 14=true := by decide +kernel
private theorem no88801a0 {u v:ℤ} : ¬ Parameters curve88801a0 u v := by
  apply misses (b:=box88801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88801a0
private def shape88801o0 : Shape 88801:=primeShape curve88801a0 (by
  constructor
  · change Nat.Prime 88801;norm_num
  · decide +kernel) no88801a0
theorem viaConic88801 : PowerfulEuclid.Cube.Primitive.SquareGoal 88801:=squareGoal (by decide +kernel) (clearNorm 88801 88801 (by norm_num) (by decide) (by decide) [shape88801o0] (by decide +kernel))
private def curve88817a0 : Chart := ⟨88817,7401823,25413428,11040322900829,216742750609,27932543657563292,-4409197900913,-86561026304,3469,-38698363748627777786,-36880,411414140977051728091,257665,17,13⟩
private def box88817a0 := curve88817a0.asBox
private theorem pass88817a0 : window curve88817a0 box88817a0 qs29 0 14=true := by decide +kernel
private theorem no88817a0 {u v:ℤ} : ¬ Parameters curve88817a0 u v := by
  apply misses (b:=box88817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88817a0
private def shape88817o0 : Shape 88817:=primeShape curve88817a0 (by
  constructor
  · change Nat.Prime 88817;norm_num
  · decide +kernel) no88817a0
theorem viaConic88817 : PowerfulEuclid.Cube.Primitive.SquareGoal 88817:=squareGoal (by decide +kernel) (clearNorm 88817 88817 (by norm_num) (by decide) (by decide) [shape88817o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,19,5,3,7,191,3,5,23,3,0,7,3,11,101,3,0,5,3,0,13,3,5,0,3,7,29,3,0,0,3]
private def accepted : List ℕ:=[88337,88513,88609,88657,88721,88801,88817]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5521+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5521 {b : ℕ} (lo : 88337≤b) (hi : b<88849) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5521,by omega⟩
  have eq : 16*(5521+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic88337
  · exact viaConic88513
  · exact viaConic88609
  · exact viaConic88657
  · exact viaConic88721
  · exact viaConic88801
  · exact viaConic88817
#print axioms conicRange5521
end PrimeQuartic191889.AllSmall
