import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape18721o0 : Shape 18721:=badShape 18721 97 763569 2445040 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape18721o1 : Shape 18721:=badShape 18721 97 828945 2423656 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic18721 : PowerfulEuclid.Cube.Primitive.SquareGoal 18721:=squareGoal (by decide +kernel) (clearNorm 18721 97 (by norm_num) (by decide) (by decide) [shape18721o0,shape18721o1] (by decide +kernel))
private def curve18737a0 : Chart := ⟨18737,2548928,284713,34623337544346668862856629071415297,18312923911862127534873977588587072,42892058651499231465777233932470468296,7890086909847832861774816611599060,4173212968072608464569919266600193,-3495650342997792,-34167856444089898978979502784246785812786037009797153,1622364102638753,15857622565152723171591653200496891094167321690088374,827757,51,40⟩
private def box18737a0 := curve18737a0.asBox
private theorem pass18737a0 : window curve18737a0 box18737a0 qs29 0 41=true := by decide +kernel
private theorem no18737a0 {u v:ℤ} : ¬ Parameters curve18737a0 u v := by
  apply misses (b:=box18737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤40 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18737a0
private def curve18737a1 : Chart := ⟨18737,2548928,284713,572569479620368965768920089033195194361918725744076817,302842592835107584074861966596134029043848245465795648,709310119814106859213834851278513334015288701940453993608,-135066612462391365667984935767110529775290141157530250,-71439230660156397333898259164281409810478738537064847,-3878743732247862821633109,649003525462458263757815857576525181384917981652255963287595459075257425424017680,-22191539586947209197841744,3713157770034416355649691935325912318186344267217103195176584712948569854358876669,827757,62,33⟩
private def box18737a1 := curve18737a1.asBox
private theorem pass18737a1 : window curve18737a1 box18737a1 qs29 0 34=true := by decide +kernel
private theorem no18737a1 {u v:ℤ} : ¬ Parameters curve18737a1 u v := by
  apply misses (b:=box18737a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18737a1
private def shape18737o0 : Shape 18737:=doubleShape curve18737a0 curve18737a1 41 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no18737a0 no18737a1
private def shape18737o1 : Shape 18737:=badShape 18737 41 1346488 2182903 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic18737 : PowerfulEuclid.Cube.Primitive.SquareGoal 18737:=squareGoal (by decide +kernel) (clearNorm 18737 41 (by norm_num) (by decide) (by decide) [shape18737o0,shape18737o1] (by decide +kernel))
private def curve18913a0 : Chart := ⟨18913,2512169,673956,68031041156134043,23923852393404271,89416003521848433804,-11488549267515921,-4040072770011130,-2931439,44264360065186210213284052,-6273864,94734557019951435985382993,821973,45,44⟩
private def box18913a0 := curve18913a0.asBox
private theorem pass18913a0 : window curve18913a0 box18913a0 qs29 0 45=true := by decide +kernel
private theorem no18913a0 {u v:ℤ} : ¬ Parameters curve18913a0 u v := by
  apply misses (b:=box18913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤44 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18913a0
private def shape18913o0 : Shape 18913:=primeShape curve18913a0 (by
  constructor
  · change Nat.Prime 18913;norm_num
  · decide +kernel) no18913a0
theorem viaConic18913 : PowerfulEuclid.Cube.Primitive.SquareGoal 18913:=squareGoal (by decide +kernel) (clearNorm 18913 18913 (by norm_num) (by decide) (by decide) [shape18913o0] (by decide +kernel))
private def curve19009a0 : Chart := ⟨19009,1508948,2142855,48414068194284,1749396654269,56296167582118850,16357079771191,591047637445,11819,224798680419632734522,146016,2777240385832396426429,818858,45,43⟩
private def box19009a0 := curve19009a0.asBox
private theorem pass19009a0 : window curve19009a0 box19009a0 qs29 0 44=true := by decide +kernel
private theorem no19009a0 {u v:ℤ} : ¬ Parameters curve19009a0 u v := by
  apply misses (b:=box19009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19009a0
private def shape19009o0 : Shape 19009:=primeShape curve19009a0 (by
  constructor
  · change Nat.Prime 19009;norm_num
  · decide +kernel) no19009a0
theorem viaConic19009 : PowerfulEuclid.Cube.Primitive.SquareGoal 19009:=squareGoal (by decide +kernel) (clearNorm 19009 19009 (by norm_num) (by decide) (by decide) [shape19009o0] (by decide +kernel))
private def curve19073a0 : Chart := ⟨19073,2149396,1522649,103128751,5750,151189218164,-26885217,-1499,-82,3231978490157,-235,9262377380328,816796,42,36⟩
private def box19073a0 := curve19073a0.asBox
private theorem pass19073a0 : window curve19073a0 box19073a0 qs29 0 37=true := by decide +kernel
private theorem no19073a0 {u v:ℤ} : ¬ Parameters curve19073a0 u v := by
  apply misses (b:=box19073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19073a0
private def shape19073o0 : Shape 19073:=primeShape curve19073a0 (by
  constructor
  · change Nat.Prime 19073;norm_num
  · decide +kernel) no19073a0
theorem viaConic19073 : PowerfulEuclid.Cube.Primitive.SquareGoal 19073:=squareGoal (by decide +kernel) (clearNorm 19073 19073 (by norm_num) (by decide) (by decide) [shape19073o0] (by decide +kernel))
private def curve19121a0 : Chart := ⟨19121,2260456,1371575,98875075489411,57521240586,148604317288166950,-47078499209440,-27388233749,-107804,7627848941321007471943,-291425,20620254143858062803894,815258,70,21⟩
private def box19121a0 := curve19121a0.asBox
private theorem pass19121a0 : window curve19121a0 box19121a0 qs29 0 22=true := by decide +kernel
private theorem no19121a0 {u v:ℤ} : ¬ Parameters curve19121a0 u v := by
  apply misses (b:=box19121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19121a0
private def shape19121o0 : Shape 19121:=primeShape curve19121a0 (by
  constructor
  · change Nat.Prime 19121;norm_num
  · decide +kernel) no19121a0
theorem viaConic19121 : PowerfulEuclid.Cube.Primitive.SquareGoal 19121:=squareGoal (by decide +kernel) (clearNorm 19121 19121 (by norm_num) (by decide) (by decide) [shape19121o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,0,3,137,5,3,31,37,3,5,79,3,0,23,3,67,7,3,0,5,3,19,0,3,5,0,3,107,29,3,7]
private def accepted : List ℕ:=[18721,18737,18913,19009,19073,19121]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1169+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1169 {b : ℕ} (lo : 18705≤b) (hi : b<19217) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1169,by omega⟩
  have eq : 16*(1169+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic18721
  · exact viaConic18737
  · exact viaConic18913
  · exact viaConic19009
  · exact viaConic19073
  · exact viaConic19121
#print axioms conicRange1169
end PrimeQuartic191889.AllSmall
