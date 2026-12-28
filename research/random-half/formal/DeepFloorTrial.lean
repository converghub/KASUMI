import DeepFloorReject

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Chart
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

open Extra.Multi

def prior : Book :=
  [⟨0,4455568906⟩,
   ⟨3,132349748⟩,
   ⟨5,68563651⟩,
   ⟨8,140502533⟩,
   ⟨10,72412785⟩,
   ⟨13,147825313⟩,
   ⟨15,153525739⟩,
   ⟨18,78083796⟩,
   ⟨20,159358683⟩,
   ⟨23,80786731⟩,
   ⟨25,164147823⟩,
   ⟨28,166985159⟩,
   ⟨30,84482171⟩,
   ⟨33,170067551⟩,
   ⟨35,85686706⟩,
   ⟨38,171995366⟩,
   ⟨40,86306144⟩,
   ⟨43,259135960⟩,
   ⟨46,86306144⟩,
   ⟨48,171995366⟩,
   ⟨51,85686706⟩,
   ⟨53,170067551⟩,
   ⟨56,84482171⟩,
   ⟨58,166985159⟩,
   ⟨61,164147823⟩,
   ⟨63,80786731⟩,
   ⟨66,159358683⟩,
   ⟨68,78083796⟩,
   ⟨71,153525739⟩,
   ⟨73,147825313⟩,
   ⟨76,72412785⟩,
   ⟨78,140502533⟩,
   ⟨81,68563651⟩,
   ⟨83,132349748⟩,
   ⟨86,4455568906⟩]

def guess (i : ℕ) : ℕ :=
  (if i<985 then
    0 else
    (if i<1477 then
     0 else
     (if i<1723 then
      0 else
      (if i<1846 then
       (if i<1784 then
        0 else
        (if i<1815 then
         0 else
         (if i<1830 then
          (if i<1822 then
           0 else
           (if i<1826 then
            (if i<1824 then
             3 else
             (if i<1825 then
              5 else
              8)) else
            (if i<1828 then
             (if i<1827 then
              8 else
              10) else
             13))) else
          (if i<1838 then
           (if i<1834 then
            (if i<1832 then
             15 else
             (if i<1833 then
              18 else
              20)) else
            (if i<1836 then
             (if i<1835 then
              20 else
              23) else
             (if i<1837 then
              25 else
              28))) else
           (if i<1842 then
            (if i<1840 then
             (if i<1839 then
              28 else
              30) else
             33) else
            (if i<1844 then
             (if i<1843 then
              35 else
              38) else
             38)))))) else
       (if i<1908 then
        (if i<1877 then
         (if i<1861 then
          (if i<1853 then
           (if i<1849 then
            43 else
            (if i<1851 then
             (if i<1850 then
              43 else
              48) else
             48)) else
           (if i<1857 then
            (if i<1855 then
             (if i<1854 then
              51 else
              53) else
             (if i<1856 then
              53 else
              56)) else
            (if i<1859 then
             58 else
             (if i<1860 then
              61 else
              63)))) else
          (if i<1869 then
           (if i<1865 then
            (if i<1863 then
             66 else
             (if i<1864 then
              68 else
              71)) else
            (if i<1867 then
             (if i<1866 then
              71 else
              73) else
             (if i<1868 then
              73 else
              76))) else
           (if i<1873 then
            (if i<1871 then
             78 else
             (if i<1872 then
              81 else
              83)) else
            (if i<1875 then
             (if i<1874 then
              83 else
              86) else
             86)))) else
         86) else
        86)))))

theorem within : ∀ b ∈ prior, b.x ≤ 2*43 ∧ 5077+b.x+3695 ≤ 10240 := by
  simp [prior]

theorem comparison : Multi.verify 10240 5077 3695 1725 245 43
    22692901435757092414083 6343077162124263561 892729200074160000000 prior guess = true := by
  decide +kernel

theorem test {D : Plan}
    (hr : Supply D (349999/50000000))
    (hx : intercept D = 24672648567/1250000000) (hy : rise D = 845774181/40000000000)
    (hz : ∀ x ≤ 2*43, |drift 128 80 (5077+x)| ≤ D.z) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) 3695 (51201/100) := by
  apply reject (n:=51) (v:=1647557216949/80000000000) (u:=11159115000927/550000000000) (J:=17761257801/250000000) (L:=25655150157/200000000000)
    (scale:=44000000000000000000) hr hx hy _ _ hz _ _ _ _ _ _ _ _ _ _ within _ _ _ _ _ comparison
  all_goals norm_num [averageWeight]

end Kasumi.Grid.Deep.Tide.Chart
#print axioms Kasumi.Grid.Deep.Tide.Chart.comparison
#print axioms Kasumi.Grid.Deep.Tide.Chart.test
