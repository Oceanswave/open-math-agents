import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve24337a0 : Chart := ⟨24337,3795948,73007,8549222947,1957509918,16138580959644,2331800318,533910775,-1157,-5092879710033369,-1285,-5656309790313638,680343,46,19⟩
private def box24337a0 := curve24337a0.asBox
private theorem pass24337a0 : window curve24337a0 box24337a0 qs29 0 20=true := by decide +kernel
private theorem no24337a0 {u v:ℤ} : ¬ Parameters curve24337a0 u v := by
  apply misses (b:=box24337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24337a0
private def shape24337o0 : Shape 24337:=primeShape curve24337a0 (by
  constructor
  · change Nat.Prime 24337;norm_num
  · decide +kernel) no24337a0
theorem viaConic24337 : PowerfulEuclid.Cube.Primitive.SquareGoal 24337:=squareGoal (by decide +kernel) (clearNorm 24337 24337 (by norm_num) (by decide) (by decide) [shape24337o0] (by decide +kernel))
private def curve24481a0 : Chart := ⟨24481,3081015,2275804,148235653,419265,259650169380,-31409631,-88838,-95,5226637487034,-219,12048774838531,677339,35,32⟩
private def box24481a0 := curve24481a0.asBox
private theorem pass24481a0 : window curve24481a0 box24481a0 qs29 0 33=true := by decide +kernel
private theorem no24481a0 {u v:ℤ} : ¬ Parameters curve24481a0 u v := by
  apply misses (b:=box24481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24481a0
private def shape24481o0 : Shape 24481:=primeShape curve24481a0 (by
  constructor
  · change Nat.Prime 24481;norm_num
  · decide +kernel) no24481a0
theorem viaConic24481 : PowerfulEuclid.Cube.Primitive.SquareGoal 24481:=squareGoal (by decide +kernel) (clearNorm 24481 24481 (by norm_num) (by decide) (by decide) [shape24481o0] (by decide +kernel))
private def curve24593a0 : Chart := ⟨24593,3672916,1176401,1203740,620379,1466768282,-544899,-280828,13,-8631537883,15,-9959466788,675024,48,36⟩
private def box24593a0 := curve24593a0.asBox
private theorem pass24593a0 : window curve24593a0 box24593a0 qs29 0 37=true := by decide +kernel
private theorem no24593a0 {u v:ℤ} : ¬ Parameters curve24593a0 u v := by
  apply misses (b:=box24593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24593a0
private def shape24593o0 : Shape 24593:=primeShape curve24593a0 (by
  constructor
  · change Nat.Prime 24593;norm_num
  · decide +kernel) no24593a0
theorem viaConic24593 : PowerfulEuclid.Cube.Primitive.SquareGoal 24593:=squareGoal (by decide +kernel) (clearNorm 24593 24593 (by norm_num) (by decide) (by decide) [shape24593o0] (by decide +kernel))
private def shape24641o0 : Shape 24641:=badShape 24641 41 626780 3816889 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve24641a0 : Chart := ⟨24641,3392300,1858439,1873704559214171628977516620502674053189,812644783504425462128294966102966144450,2002450303066903619363234607674168635105420,-744075567028278636327878755674121298354,-322713164732985049461826303094913225991,-580933727664898935,461959888999214154267280431899369673193737374280039591816649,-146673297670521611,116634956939713711529088733081898689329196783369587185058684,674038,51,38⟩
private def box24641a0 := curve24641a0.asBox
private theorem pass24641a0 : window curve24641a0 box24641a0 qs29 0 39=true := by decide +kernel
private theorem no24641a0 {u v:ℤ} : ¬ Parameters curve24641a0 u v := by
  apply misses (b:=box24641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24641a0
private def curve24641a1 : Chart := ⟨24641,3392300,1858439,202237590464050865316404008722757554727464657069371606763501,87712506281121305995669330801952484711593936650778090871050,216133713463525812949373542885096426124427586915764895465493480,29974398050080841706265606863658840353523890197250976596907,13000202243350461971998401598057692711557947921560119603851,-2655305066418250771923457497,-85060029190398648294083397511965403699675641757029461675669075519367249360071348780755298,-9746202555522428410921082323,-312209803819842398442312364559186290102158205686816321488885626102342705151480700139488415,674038,90,21⟩
private def box24641a1 := curve24641a1.asBox
private theorem pass24641a1 : window curve24641a1 box24641a1 qs29 0 22=true := by decide +kernel
private theorem no24641a1 {u v:ℤ} : ¬ Parameters curve24641a1 u v := by
  apply misses (b:=box24641a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24641a1
private def shape24641o1 : Shape 24641:=doubleShape curve24641a0 curve24641a1 41 601 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no24641a0 no24641a1
theorem viaConic24641 : PowerfulEuclid.Cube.Primitive.SquareGoal 24641:=squareGoal (by decide +kernel) (clearNorm 24641 41 (by norm_num) (by decide) (by decide) [shape24641o0,shape24641o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,7,3,5,13,3,53,23,3,0,11,3,19,5,3,7,0,3,5,0,3,11,7,3,59,29,3,31,5,3,13,19]
private def accepted : List ℕ:=[24337,24481,24593,24641]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1521+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1521 {b : ℕ} (lo : 24337≤b) (hi : b<24849) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1521,by omega⟩
  have eq : 16*(1521+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic24337
  · exact viaConic24481
  · exact viaConic24593
  · exact viaConic24641
#print axioms conicRange1521
end PrimeQuartic191889.AllSmall
