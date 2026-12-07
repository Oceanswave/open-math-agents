import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve123169a0 : Chart := ⟨123169,29513097,31583620,3618113148117,194188172288,18462244632440385,-886101404537,-47558051715,3240,-14649769519410836243,-25547,115511624047033528858,201628,13,8⟩
private def box123169a0 := curve123169a0.asBox
private theorem pass123169a0 : window curve123169a0 box123169a0 qs29 0 9=true := by decide +kernel
private theorem no123169a0 {u v:ℤ} : ¬ Parameters curve123169a0 u v := by
  apply misses (b:=box123169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123169a0
private def shape123169o0 : Shape 123169:=primeShape curve123169a0 (by
  constructor
  · change Nat.Prime 123169;norm_num
  · decide +kernel) no123169a0
theorem viaConic123169 : PowerfulEuclid.Cube.Primitive.SquareGoal 123169:=squareGoal (by decide +kernel) (clearNorm 123169 123169 (by norm_num) (by decide) (by decide) [shape123169o0] (by decide +kernel))
private def curve123217a0 : Chart := ⟨123217,43226703,1478348,424787549152,123884397,2792823464697669,-135271907237,-39450494,-6269,5575420005461797133,2927,-2603167069067902410,201569,8,7⟩
private def box123217a0 := curve123217a0.asBox
private theorem pass123217a0 : window curve123217a0 box123217a0 qs29 0 8=true := by decide +kernel
private theorem no123217a0 {u v:ℤ} : ¬ Parameters curve123217a0 u v := by
  apply misses (b:=box123217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123217a0
private def shape123217o0 : Shape 123217:=primeShape curve123217a0 (by
  constructor
  · change Nat.Prime 123217;norm_num
  · decide +kernel) no123217a0
theorem viaConic123217 : PowerfulEuclid.Cube.Primitive.SquareGoal 123217:=squareGoal (by decide +kernel) (clearNorm 123217 123217 (by norm_num) (by decide) (by decide) [shape123217o0] (by decide +kernel))
private def curve123377a0 : Chart := ⟨123377,35505272,24847657,309034919715153418891,6755049593989969756,1812590340354857874398236,-57998093546648717549,-1267753167265359073,172914152,-58821536238162945924594468871751,-70753449,24068744612231125235865902977100,201373,11,8⟩
private def box123377a0 := curve123377a0.asBox
private theorem pass123377a0 : window curve123377a0 box123377a0 qs29 0 9=true := by decide +kernel
private theorem no123377a0 {u v:ℤ} : ¬ Parameters curve123377a0 u v := by
  apply misses (b:=box123377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123377a0
private def shape123377o0 : Shape 123377:=primeShape curve123377a0 (by
  constructor
  · change Nat.Prime 123377;norm_num
  · decide +kernel) no123377a0
theorem viaConic123377 : PowerfulEuclid.Cube.Primitive.SquareGoal 123377:=squareGoal (by decide +kernel) (clearNorm 123377 123377 (by norm_num) (by decide) (by decide) [shape123377o0] (by decide +kernel))
private def curve123457a0 : Chart := ⟨123457,42973983,5909552,48387540371429150804,5003406409284470421,310934174366707961676867,4041390494078302867,417891030320528852,-60457258,-1570052491774669833156834365061,70090117,1820214255245055047688947454361,201275,11,6⟩
private def box123457a0 := curve123457a0.asBox
private theorem pass123457a0 : window curve123457a0 box123457a0 qs29 0 7=true := by decide +kernel
private theorem no123457a0 {u v:ℤ} : ¬ Parameters curve123457a0 u v := by
  apply misses (b:=box123457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123457a0
private def shape123457o0 : Shape 123457:=primeShape curve123457a0 (by
  constructor
  · change Nat.Prime 123457;norm_num
  · decide +kernel) no123457a0
theorem viaConic123457 : PowerfulEuclid.Cube.Primitive.SquareGoal 123457:=squareGoal (by decide +kernel) (clearNorm 123457 123457 (by norm_num) (by decide) (by decide) [shape123457o0] (by decide +kernel))
private def curve123553a0 : Chart := ⟨123553,43105204,5293431,4148391606854,827142723603,25999733575074272,2049659573715,408679112999,9419,120997301046690236336,-18887,-242624060395884753549,201158,9,8⟩
private def box123553a0 := curve123553a0.asBox
private theorem pass123553a0 : window curve123553a0 box123553a0 qs29 0 9=true := by decide +kernel
private theorem no123553a0 {u v:ℤ} : ¬ Parameters curve123553a0 u v := by
  apply misses (b:=box123553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123553a0
private def shape123553o0 : Shape 123553:=primeShape curve123553a0 (by
  constructor
  · change Nat.Prime 123553;norm_num
  · decide +kernel) no123553a0
theorem viaConic123553 : PowerfulEuclid.Cube.Primitive.SquareGoal 123553:=squareGoal (by decide +kernel) (clearNorm 123553 123553 (by norm_num) (by decide) (by decide) [shape123553o0] (by decide +kernel))
private def curve123601a0 : Chart := ⟨123601,7384060,42822351,27772056661344391,802247145373468,61500484180931515938,2796977488127258,80795860129695,-35449,-219565171639438887742341,1714670,10620378934666610557283981,201099,20,9⟩
private def box123601a0 := curve123601a0.asBox
private theorem pass123601a0 : window curve123601a0 box123601a0 qs29 0 10=true := by decide +kernel
private theorem no123601a0 {u v:ℤ} : ¬ Parameters curve123601a0 u v := by
  apply misses (b:=box123601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123601a0
private def shape123601o0 : Shape 123601:=primeShape curve123601a0 (by
  constructor
  · change Nat.Prime 123601;norm_num
  · decide +kernel) no123601a0
theorem viaConic123601 : PowerfulEuclid.Cube.Primitive.SquareGoal 123601:=squareGoal (by decide +kernel) (clearNorm 123601 123601 (by norm_num) (by decide) (by decide) [shape123601o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,5,3,0,11,3,5,43,3,317,19,3,7,0,3,11,5,3,0,7,3,5,149,3,0,29,3,0,13,3,53]
private def accepted : List ℕ:=[123169,123217,123377,123457,123553,123601]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7697+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7697 {b : ℕ} (lo : 123153≤b) (hi : b<123665) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7697,by omega⟩
  have eq : 16*(7697+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic123169
  · exact viaConic123217
  · exact viaConic123377
  · exact viaConic123457
  · exact viaConic123553
  · exact viaConic123601
#print axioms conicRange7697
end PrimeQuartic191889.AllSmall
