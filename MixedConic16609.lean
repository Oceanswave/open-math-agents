import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def curve16609a0 : Chart := ⟨16609,2010752,733905,17307559398186837977877573045825952,6258478136895516212463349726622281,19093823112556743945122965577478153096,4507224029467737809166315745094407,1629829047385450147229420749393784,1006054939041172,5002509322484859175651254837068211687780239098140769,-4066222838523605,-20218893489456571218422063410104419181140579421393577,906088,91,26⟩
private def box16609a0 := curve16609a0.asBox
private theorem pass16609a0 : window curve16609a0 box16609a0 qs29 0 27=true := by decide +kernel
private theorem no16609a0 {u v:ℤ} : ¬ Parameters curve16609a0 u v := by
  apply misses (b:=box16609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16609a0
private def curve16609a1 : Chart := ⟨16609,2010752,733905,670102018940941657820393879873129555843651150191326,242311393318069760887530822164401585196404170863209,739261332330908013812573091400267892708997159629034470,-122190740563388001542993029069554237825609185630779,-44184628250002037348440277726644768807211649970935,134973726937059541897040,-18194687512234718419692238475443660127665948346417948620005373573598445470881,993440322407078935022799,-133917441849103987177820388053980807741723549743029342405377791117289228269623,906088,89,27⟩
private def box16609a1 := curve16609a1.asBox
private theorem pass16609a1 : window curve16609a1 box16609a1 qs29 0 28=true := by decide +kernel
private theorem no16609a1 {u v:ℤ} : ¬ Parameters curve16609a1 u v := by
  apply misses (b:=box16609a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16609a1
private def shape16609o0 : Shape 16609:=doubleShape curve16609a0 curve16609a1 17 977 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no16609a0 no16609a1
private def curve16609a2 : Chart := ⟨16609,1926577,932760,252245141181304085184643808321,132306897753260973645266891016,163092307456131903708553753532185,60743182945748974866699766593,31860840044622841222804241609,-4362942852690,-171351431704517948461471916849595540990534787,2660782304117,104500304647214943951211486276423850294702832,906088,128,34⟩
private def box16609a2 := curve16609a2.asBox
private theorem pass16609a2 : window curve16609a2 box16609a2 qs29 0 35=true := by decide +kernel
private theorem no16609a2 {u v:ℤ} : ¬ Parameters curve16609a2 u v := by
  apply misses (b:=box16609a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16609a2
private def curve16609a3 : Chart := ⟨16609,1926577,932760,6051159813885077473151033553417957232991137,3173936983874554915776778541521904781865584,3912454419421431459985286055557792403214087079,-1939761789739689996941182743985461725677574,-1017438288480547278423715540248457316229695,19436504384023140536,-24376830008440348123861108959781473498622740850106760662457892777,42808840054862205577,-53689891775688020689298654857702446233040847555150521292465256898,906088,70,64⟩
private def box16609a3 := curve16609a3.asBox
private theorem pass16609a3 : window curve16609a3 box16609a3 qs29 0 65=true := by decide +kernel
private theorem no16609a3 {u v:ℤ} : ¬ Parameters curve16609a3 u v := by
  apply misses (b:=box16609a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤64 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16609a3
private def shape16609o1 : Shape 16609:=doubleShape curve16609a2 curve16609a3 17 977 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no16609a2 no16609a3
theorem viaConic16609 : PowerfulEuclid.Cube.Primitive.SquareGoal 16609:=squareGoal (by decide +kernel) (clearNorm 16609 17 (by norm_num) (by decide) (by decide) [shape16609o0,shape16609o1] (by decide +kernel))
#print axioms viaConic16609
end PrimeQuartic191889.AllSmall
