import DeepFloorAdvantage

-- Reproduced by scratch/deep-floor/emit_spread.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Card
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

open Extra.Multi
def prior : Book :=
  [⟨0,45554355371⟩,
   ⟨5,675007012⟩,
   ⟨6,692307023⟩,
   ⟨8,703582482⟩,
   ⟨9,719915084⟩,
   ⟨11,730397865⟩,
   ⟨12,745659445⟩,
   ⟨14,755295519⟩,
   ⟨16,764462241⟩,
   ⟨17,777665398⟩,
   ⟨19,785925551⟩,
   ⟨20,797837167⟩,
   ⟨22,805149498⟩,
   ⟨23,815694927⟩,
   ⟨25,822023296⟩,
   ⟨27,827837623⟩,
   ⟨28,835945835⟩,
   ⟨30,840739593⟩,
   ⟨31,847339204⟩,
   ⟨33,851089231⟩,
   ⟨35,854307678⟩,
   ⟨36,858306094⟩,
   ⟨38,860460179⟩,
   ⟨39,862869155⟩,
   ⟨41,863948604⟩,
   ⟨43,1728977054⟩,
   ⟨45,863948604⟩,
   ⟨47,862869155⟩,
   ⟨48,860460179⟩,
   ⟨50,858306094⟩,
   ⟨51,854307678⟩,
   ⟨53,851089231⟩,
   ⟨55,847339204⟩,
   ⟨56,840739593⟩,
   ⟨58,835945835⟩,
   ⟨59,827837623⟩,
   ⟨61,822023296⟩,
   ⟨63,815694927⟩,
   ⟨64,805149498⟩,
   ⟨66,797837167⟩,
   ⟨67,785925551⟩,
   ⟨69,777665398⟩,
   ⟨70,764462241⟩,
   ⟨72,755295519⟩,
   ⟨74,745659445⟩,
   ⟨75,730397865⟩,
   ⟨77,719915084⟩,
   ⟨78,703582482⟩,
   ⟨80,692307023⟩,
   ⟨81,675007012⟩,
   ⟨86,45554355371⟩]

def guess (i : ℕ) : ℕ :=
  (if i<987 then
    0 else
    (if i<1481 then
     0 else
     (if i<1728 then
      0 else
      (if i<1851 then
       (if i<1789 then
        0 else
        (if i<1820 then
         0 else
         (if i<1835 then
          (if i<1827 then
           0 else
           (if i<1831 then
            (if i<1829 then
             (if i<1828 then
              0 else
              5) else
             (if i<1830 then
              6 else
              8)) else
            (if i<1833 then
             (if i<1832 then
              9 else
              11) else
             (if i<1834 then
              12 else
              14)))) else
          (if i<1843 then
           (if i<1839 then
            (if i<1837 then
             (if i<1836 then
              16 else
              17) else
             (if i<1838 then
              19 else
              20)) else
            (if i<1841 then
             (if i<1840 then
              22 else
              23) else
             (if i<1842 then
              25 else
              27))) else
           (if i<1847 then
            (if i<1845 then
             (if i<1844 then
              28 else
              30) else
             (if i<1846 then
              31 else
              35)) else
            (if i<1849 then
             (if i<1848 then
              36 else
              38) else
             (if i<1850 then
              38 else
              39))))))) else
       (if i<1913 then
        (if i<1882 then
         (if i<1866 then
          (if i<1858 then
           (if i<1854 then
            (if i<1852 then
             41 else
             (if i<1853 then
              43 else
              45)) else
            (if i<1856 then
             (if i<1855 then
              47 else
              48) else
             (if i<1857 then
              48 else
              50))) else
           (if i<1862 then
            (if i<1860 then
             (if i<1859 then
              51 else
              55) else
             (if i<1861 then
              56 else
              58)) else
            (if i<1864 then
             (if i<1863 then
              59 else
              61) else
             (if i<1865 then
              63 else
              64)))) else
          (if i<1874 then
           (if i<1870 then
            (if i<1868 then
             (if i<1867 then
              66 else
              67) else
             (if i<1869 then
              69 else
              70)) else
            (if i<1872 then
             (if i<1871 then
              72 else
              74) else
             (if i<1873 then
              75 else
              77))) else
           (if i<1878 then
            (if i<1876 then
             (if i<1875 then
              78 else
              80) else
             (if i<1877 then
              81 else
              86)) else
            86))) else
         86) else
        86)))))

theorem within : ∀ b ∈ prior, b.x ≤ 2*43 ∧ 5077+b.x+3704 ≤ 10240 := by
  simp [prior]

theorem comparison : Spread.verify 10240 5077 3704 1730 245 43
    39196082619456293442507 10956224189123727969 1541929417249200000000 432275183909100000000 prior guess = true := by
  decide +kernel

theorem test {D : Plan} (hr : Supply D (349999/50000000))
    (hx : intercept D = 24672648567/1250000000) (hy : rise D = 845774181/40000000000)
    (hz : ∀ x ≤ 2*43, |drift 128 80 (5077+x)| ≤ D.z) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) 3704 (5120001/10000) := by
  apply advantage (n:=51) (v:=1647557216949/80000000000) (u:=3854823543123/190000000000) (J:=17761257801/250000000) (L:=25655150157/200000000000)
    (scale:=76000000000000000000) hr hx hy _ _ hz _ _ _ _ _ _ _ _ _ _ within _ _ _ _ _ _ comparison
  all_goals norm_num [averageWeight]

end Kasumi.Grid.Deep.Tide.Card
#print axioms Kasumi.Grid.Deep.Tide.Card.comparison
#print axioms Kasumi.Grid.Deep.Tide.Card.test
