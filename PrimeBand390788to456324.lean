import PrimeDiv390788x1024
import PrimeDiv391812x1024
import PrimeDiv392836x1024
import PrimeDiv393860x1024
import PrimeDiv394884x1024
import PrimeDiv395908x1024
import PrimeDiv396932x1024
import PrimeDiv397956x1024
import PrimeDiv398980x1024
import PrimeDiv400004x1024
import PrimeDiv401028x1024
import PrimeDiv402052x1024
import PrimeDiv403076x1024
import PrimeDiv404100x1024
import PrimeDiv405124x1024
import PrimeDiv406148x1024
import PrimeDiv407172x1024
import PrimeDiv408196x1024
import PrimeDiv409220x1024
import PrimeDiv410244x1024
import PrimeDiv411268x1024
import PrimeDiv412292x1024
import PrimeDiv413316x1024
import PrimeDiv414340x1024
import PrimeDiv415364x1024
import PrimeDiv416388x1024
import PrimeDiv417412x1024
import PrimeDiv418436x1024
import PrimeDiv419460x1024
import PrimeDiv420484x1024
import PrimeDiv421508x1024
import PrimeDiv422532x1024
import PrimeDiv423556x1024
import PrimeDiv424580x1024
import PrimeDiv425604x1024
import PrimeDiv426628x1024
import PrimeDiv427652x1024
import PrimeDiv428676x1024
import PrimeDiv429700x1024
import PrimeDiv430724x1024
import PrimeDiv431748x1024
import PrimeDiv432772x1024
import PrimeDiv433796x1024
import PrimeDiv434820x1024
import PrimeDiv435844x1024
import PrimeDiv436868x1024
import PrimeDiv437892x1024
import PrimeDiv438916x1024
import PrimeDiv439940x1024
import PrimeDiv440964x1024
import PrimeDiv441988x1024
import PrimeDiv443012x1024
import PrimeDiv444036x1024
import PrimeDiv445060x1024
import PrimeDiv446084x1024
import PrimeDiv447108x1024
import PrimeDiv448132x1024
import PrimeDiv449156x1024
import PrimeDiv450180x1024
import PrimeDiv451204x1024
import PrimeDiv452228x1024
import PrimeDiv453252x1024
import PrimeDiv454276x1024
import PrimeDiv455300x1024

namespace PowerfulEuclid.PrimeFactorBound
theorem range3126305to3142689 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3142689) : Excludes 5687575723 p := by
  by_cases h : p<3134497
  · exact excludes390788 prime mod lo h
  · exact excludes391812 prime mod (by omega) hi
theorem range3142689to3159073 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3142689≤p) (hi : p<3159073) : Excludes 5687575723 p := by
  by_cases h : p<3150881
  · exact excludes392836 prime mod lo h
  · exact excludes393860 prime mod (by omega) hi
theorem range3126305to3159073 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3159073) : Excludes 5687575723 p := by
  by_cases h : p<3142689
  · exact range3126305to3142689 prime mod lo h
  · exact range3142689to3159073 prime mod (by omega) hi
theorem range3159073to3175457 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3159073≤p) (hi : p<3175457) : Excludes 5687575723 p := by
  by_cases h : p<3167265
  · exact excludes394884 prime mod lo h
  · exact excludes395908 prime mod (by omega) hi
theorem range3175457to3191841 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3175457≤p) (hi : p<3191841) : Excludes 5687575723 p := by
  by_cases h : p<3183649
  · exact excludes396932 prime mod lo h
  · exact excludes397956 prime mod (by omega) hi
theorem range3159073to3191841 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3159073≤p) (hi : p<3191841) : Excludes 5687575723 p := by
  by_cases h : p<3175457
  · exact range3159073to3175457 prime mod lo h
  · exact range3175457to3191841 prime mod (by omega) hi
theorem range3126305to3191841 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3191841) : Excludes 5687575723 p := by
  by_cases h : p<3159073
  · exact range3126305to3159073 prime mod lo h
  · exact range3159073to3191841 prime mod (by omega) hi
theorem range3191841to3208225 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3191841≤p) (hi : p<3208225) : Excludes 5687575723 p := by
  by_cases h : p<3200033
  · exact excludes398980 prime mod lo h
  · exact excludes400004 prime mod (by omega) hi
theorem range3208225to3224609 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3208225≤p) (hi : p<3224609) : Excludes 5687575723 p := by
  by_cases h : p<3216417
  · exact excludes401028 prime mod lo h
  · exact excludes402052 prime mod (by omega) hi
theorem range3191841to3224609 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3191841≤p) (hi : p<3224609) : Excludes 5687575723 p := by
  by_cases h : p<3208225
  · exact range3191841to3208225 prime mod lo h
  · exact range3208225to3224609 prime mod (by omega) hi
theorem range3224609to3240993 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3224609≤p) (hi : p<3240993) : Excludes 5687575723 p := by
  by_cases h : p<3232801
  · exact excludes403076 prime mod lo h
  · exact excludes404100 prime mod (by omega) hi
theorem range3240993to3257377 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3240993≤p) (hi : p<3257377) : Excludes 5687575723 p := by
  by_cases h : p<3249185
  · exact excludes405124 prime mod lo h
  · exact excludes406148 prime mod (by omega) hi
theorem range3224609to3257377 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3224609≤p) (hi : p<3257377) : Excludes 5687575723 p := by
  by_cases h : p<3240993
  · exact range3224609to3240993 prime mod lo h
  · exact range3240993to3257377 prime mod (by omega) hi
theorem range3191841to3257377 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3191841≤p) (hi : p<3257377) : Excludes 5687575723 p := by
  by_cases h : p<3224609
  · exact range3191841to3224609 prime mod lo h
  · exact range3224609to3257377 prime mod (by omega) hi
theorem range3126305to3257377 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3257377) : Excludes 5687575723 p := by
  by_cases h : p<3191841
  · exact range3126305to3191841 prime mod lo h
  · exact range3191841to3257377 prime mod (by omega) hi
theorem range3257377to3273761 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3257377≤p) (hi : p<3273761) : Excludes 5687575723 p := by
  by_cases h : p<3265569
  · exact excludes407172 prime mod lo h
  · exact excludes408196 prime mod (by omega) hi
theorem range3273761to3290145 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3273761≤p) (hi : p<3290145) : Excludes 5687575723 p := by
  by_cases h : p<3281953
  · exact excludes409220 prime mod lo h
  · exact excludes410244 prime mod (by omega) hi
theorem range3257377to3290145 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3257377≤p) (hi : p<3290145) : Excludes 5687575723 p := by
  by_cases h : p<3273761
  · exact range3257377to3273761 prime mod lo h
  · exact range3273761to3290145 prime mod (by omega) hi
theorem range3290145to3306529 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3290145≤p) (hi : p<3306529) : Excludes 5687575723 p := by
  by_cases h : p<3298337
  · exact excludes411268 prime mod lo h
  · exact excludes412292 prime mod (by omega) hi
theorem range3306529to3322913 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3306529≤p) (hi : p<3322913) : Excludes 5687575723 p := by
  by_cases h : p<3314721
  · exact excludes413316 prime mod lo h
  · exact excludes414340 prime mod (by omega) hi
theorem range3290145to3322913 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3290145≤p) (hi : p<3322913) : Excludes 5687575723 p := by
  by_cases h : p<3306529
  · exact range3290145to3306529 prime mod lo h
  · exact range3306529to3322913 prime mod (by omega) hi
theorem range3257377to3322913 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3257377≤p) (hi : p<3322913) : Excludes 5687575723 p := by
  by_cases h : p<3290145
  · exact range3257377to3290145 prime mod lo h
  · exact range3290145to3322913 prime mod (by omega) hi
theorem range3322913to3339297 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3322913≤p) (hi : p<3339297) : Excludes 5687575723 p := by
  by_cases h : p<3331105
  · exact excludes415364 prime mod lo h
  · exact excludes416388 prime mod (by omega) hi
theorem range3339297to3355681 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3339297≤p) (hi : p<3355681) : Excludes 5687575723 p := by
  by_cases h : p<3347489
  · exact excludes417412 prime mod lo h
  · exact excludes418436 prime mod (by omega) hi
theorem range3322913to3355681 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3322913≤p) (hi : p<3355681) : Excludes 5687575723 p := by
  by_cases h : p<3339297
  · exact range3322913to3339297 prime mod lo h
  · exact range3339297to3355681 prime mod (by omega) hi
theorem range3355681to3372065 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3355681≤p) (hi : p<3372065) : Excludes 5687575723 p := by
  by_cases h : p<3363873
  · exact excludes419460 prime mod lo h
  · exact excludes420484 prime mod (by omega) hi
theorem range3372065to3388449 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3372065≤p) (hi : p<3388449) : Excludes 5687575723 p := by
  by_cases h : p<3380257
  · exact excludes421508 prime mod lo h
  · exact excludes422532 prime mod (by omega) hi
theorem range3355681to3388449 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3355681≤p) (hi : p<3388449) : Excludes 5687575723 p := by
  by_cases h : p<3372065
  · exact range3355681to3372065 prime mod lo h
  · exact range3372065to3388449 prime mod (by omega) hi
theorem range3322913to3388449 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3322913≤p) (hi : p<3388449) : Excludes 5687575723 p := by
  by_cases h : p<3355681
  · exact range3322913to3355681 prime mod lo h
  · exact range3355681to3388449 prime mod (by omega) hi
theorem range3257377to3388449 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3257377≤p) (hi : p<3388449) : Excludes 5687575723 p := by
  by_cases h : p<3322913
  · exact range3257377to3322913 prime mod lo h
  · exact range3322913to3388449 prime mod (by omega) hi
theorem range3126305to3388449 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3388449) : Excludes 5687575723 p := by
  by_cases h : p<3257377
  · exact range3126305to3257377 prime mod lo h
  · exact range3257377to3388449 prime mod (by omega) hi
theorem range3388449to3404833 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3388449≤p) (hi : p<3404833) : Excludes 5687575723 p := by
  by_cases h : p<3396641
  · exact excludes423556 prime mod lo h
  · exact excludes424580 prime mod (by omega) hi
theorem range3404833to3421217 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3404833≤p) (hi : p<3421217) : Excludes 5687575723 p := by
  by_cases h : p<3413025
  · exact excludes425604 prime mod lo h
  · exact excludes426628 prime mod (by omega) hi
theorem range3388449to3421217 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3388449≤p) (hi : p<3421217) : Excludes 5687575723 p := by
  by_cases h : p<3404833
  · exact range3388449to3404833 prime mod lo h
  · exact range3404833to3421217 prime mod (by omega) hi
theorem range3421217to3437601 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3421217≤p) (hi : p<3437601) : Excludes 5687575723 p := by
  by_cases h : p<3429409
  · exact excludes427652 prime mod lo h
  · exact excludes428676 prime mod (by omega) hi
theorem range3437601to3453985 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3437601≤p) (hi : p<3453985) : Excludes 5687575723 p := by
  by_cases h : p<3445793
  · exact excludes429700 prime mod lo h
  · exact excludes430724 prime mod (by omega) hi
theorem range3421217to3453985 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3421217≤p) (hi : p<3453985) : Excludes 5687575723 p := by
  by_cases h : p<3437601
  · exact range3421217to3437601 prime mod lo h
  · exact range3437601to3453985 prime mod (by omega) hi
theorem range3388449to3453985 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3388449≤p) (hi : p<3453985) : Excludes 5687575723 p := by
  by_cases h : p<3421217
  · exact range3388449to3421217 prime mod lo h
  · exact range3421217to3453985 prime mod (by omega) hi
theorem range3453985to3470369 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3453985≤p) (hi : p<3470369) : Excludes 5687575723 p := by
  by_cases h : p<3462177
  · exact excludes431748 prime mod lo h
  · exact excludes432772 prime mod (by omega) hi
theorem range3470369to3486753 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3470369≤p) (hi : p<3486753) : Excludes 5687575723 p := by
  by_cases h : p<3478561
  · exact excludes433796 prime mod lo h
  · exact excludes434820 prime mod (by omega) hi
theorem range3453985to3486753 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3453985≤p) (hi : p<3486753) : Excludes 5687575723 p := by
  by_cases h : p<3470369
  · exact range3453985to3470369 prime mod lo h
  · exact range3470369to3486753 prime mod (by omega) hi
theorem range3486753to3503137 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3486753≤p) (hi : p<3503137) : Excludes 5687575723 p := by
  by_cases h : p<3494945
  · exact excludes435844 prime mod lo h
  · exact excludes436868 prime mod (by omega) hi
theorem range3503137to3519521 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3503137≤p) (hi : p<3519521) : Excludes 5687575723 p := by
  by_cases h : p<3511329
  · exact excludes437892 prime mod lo h
  · exact excludes438916 prime mod (by omega) hi
theorem range3486753to3519521 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3486753≤p) (hi : p<3519521) : Excludes 5687575723 p := by
  by_cases h : p<3503137
  · exact range3486753to3503137 prime mod lo h
  · exact range3503137to3519521 prime mod (by omega) hi
theorem range3453985to3519521 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3453985≤p) (hi : p<3519521) : Excludes 5687575723 p := by
  by_cases h : p<3486753
  · exact range3453985to3486753 prime mod lo h
  · exact range3486753to3519521 prime mod (by omega) hi
theorem range3388449to3519521 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3388449≤p) (hi : p<3519521) : Excludes 5687575723 p := by
  by_cases h : p<3453985
  · exact range3388449to3453985 prime mod lo h
  · exact range3453985to3519521 prime mod (by omega) hi
theorem range3519521to3535905 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3519521≤p) (hi : p<3535905) : Excludes 5687575723 p := by
  by_cases h : p<3527713
  · exact excludes439940 prime mod lo h
  · exact excludes440964 prime mod (by omega) hi
theorem range3535905to3552289 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3535905≤p) (hi : p<3552289) : Excludes 5687575723 p := by
  by_cases h : p<3544097
  · exact excludes441988 prime mod lo h
  · exact excludes443012 prime mod (by omega) hi
theorem range3519521to3552289 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3519521≤p) (hi : p<3552289) : Excludes 5687575723 p := by
  by_cases h : p<3535905
  · exact range3519521to3535905 prime mod lo h
  · exact range3535905to3552289 prime mod (by omega) hi
theorem range3552289to3568673 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3552289≤p) (hi : p<3568673) : Excludes 5687575723 p := by
  by_cases h : p<3560481
  · exact excludes444036 prime mod lo h
  · exact excludes445060 prime mod (by omega) hi
theorem range3568673to3585057 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3568673≤p) (hi : p<3585057) : Excludes 5687575723 p := by
  by_cases h : p<3576865
  · exact excludes446084 prime mod lo h
  · exact excludes447108 prime mod (by omega) hi
theorem range3552289to3585057 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3552289≤p) (hi : p<3585057) : Excludes 5687575723 p := by
  by_cases h : p<3568673
  · exact range3552289to3568673 prime mod lo h
  · exact range3568673to3585057 prime mod (by omega) hi
theorem range3519521to3585057 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3519521≤p) (hi : p<3585057) : Excludes 5687575723 p := by
  by_cases h : p<3552289
  · exact range3519521to3552289 prime mod lo h
  · exact range3552289to3585057 prime mod (by omega) hi
theorem range3585057to3601441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3585057≤p) (hi : p<3601441) : Excludes 5687575723 p := by
  by_cases h : p<3593249
  · exact excludes448132 prime mod lo h
  · exact excludes449156 prime mod (by omega) hi
theorem range3601441to3617825 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3601441≤p) (hi : p<3617825) : Excludes 5687575723 p := by
  by_cases h : p<3609633
  · exact excludes450180 prime mod lo h
  · exact excludes451204 prime mod (by omega) hi
theorem range3585057to3617825 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3585057≤p) (hi : p<3617825) : Excludes 5687575723 p := by
  by_cases h : p<3601441
  · exact range3585057to3601441 prime mod lo h
  · exact range3601441to3617825 prime mod (by omega) hi
theorem range3617825to3634209 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3617825≤p) (hi : p<3634209) : Excludes 5687575723 p := by
  by_cases h : p<3626017
  · exact excludes452228 prime mod lo h
  · exact excludes453252 prime mod (by omega) hi
theorem range3634209to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3634209≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3642401
  · exact excludes454276 prime mod lo h
  · exact excludes455300 prime mod (by omega) hi
theorem range3617825to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3617825≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3634209
  · exact range3617825to3634209 prime mod lo h
  · exact range3634209to3650593 prime mod (by omega) hi
theorem range3585057to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3585057≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3617825
  · exact range3585057to3617825 prime mod lo h
  · exact range3617825to3650593 prime mod (by omega) hi
theorem range3519521to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3519521≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3585057
  · exact range3519521to3585057 prime mod lo h
  · exact range3585057to3650593 prime mod (by omega) hi
theorem range3388449to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3388449≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3519521
  · exact range3388449to3519521 prime mod lo h
  · exact range3519521to3650593 prime mod (by omega) hi
theorem range3126305to3650593 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3126305≤p) (hi : p<3650593) : Excludes 5687575723 p := by
  by_cases h : p<3388449
  · exact range3126305to3388449 prime mod lo h
  · exact range3388449to3650593 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
