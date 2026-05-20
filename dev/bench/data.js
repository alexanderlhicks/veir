window.BENCHMARK_DATA = {
  "lastUpdate": 1779284525545,
  "repoUrl": "https://github.com/alexanderlhicks/veir",
  "entries": {
    "VeIR Benchmarks": [
      {
        "commit": {
          "author": {
            "email": "48860705+luisacicolini@users.noreply.github.com",
            "name": "Luisa Cicolini",
            "username": "luisacicolini"
          },
          "committer": {
            "email": "noreply@github.com",
            "name": "GitHub",
            "username": "web-flow"
          },
          "distinct": true,
          "id": "08825380b5c8626638be684b7bf04cb1d4d0eecc",
          "message": "fix: generalized refinement for any width `w`  (#485)\n\nWe generalize the definition of the refinement relation for every width,\nand add support for the notation `⊑`.\n\nThis PR was originally part of #457, from where I am pulling out what is\nseparately upstreamable.",
          "timestamp": "2026-05-01T07:35:19Z",
          "tree_id": "d7c09bb8d79f93f02134a28ba98f4021d6f26dad",
          "url": "https://github.com/alexanderlhicks/veir/commit/08825380b5c8626638be684b7bf04cb1d4d0eecc"
        },
        "date": 1777644101564,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "add-fold-worklist/create",
            "value": 2266000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002266s"
          },
          {
            "name": "add-fold-worklist/rewrite",
            "value": 3741000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003741s"
          },
          {
            "name": "add-fold-worklist-local/create",
            "value": 2376000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002376s"
          },
          {
            "name": "add-fold-worklist-local/rewrite",
            "value": 3129000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003129s"
          },
          {
            "name": "add-zero-worklist/create",
            "value": 2309000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002309s"
          },
          {
            "name": "add-zero-worklist/rewrite",
            "value": 2388000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002388s"
          },
          {
            "name": "add-zero-reuse-worklist/create",
            "value": 1963000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001963s"
          },
          {
            "name": "add-zero-reuse-worklist/rewrite",
            "value": 1958000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001958s"
          },
          {
            "name": "mul-two-worklist/create",
            "value": 2331000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002331s"
          },
          {
            "name": "mul-two-worklist/rewrite",
            "value": 5237000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.005237s"
          },
          {
            "name": "add-fold-forwards/create",
            "value": 2229000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002229s"
          },
          {
            "name": "add-fold-forwards/rewrite",
            "value": 3008000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003008s"
          },
          {
            "name": "add-zero-forwards/create",
            "value": 2333000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002333s"
          },
          {
            "name": "add-zero-forwards/rewrite",
            "value": 1993000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001993s"
          },
          {
            "name": "add-zero-reuse-forwards/create",
            "value": 2033000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002033s"
          },
          {
            "name": "add-zero-reuse-forwards/rewrite",
            "value": 1585000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001585s"
          },
          {
            "name": "mul-two-forwards/create",
            "value": 2305000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002305s"
          },
          {
            "name": "mul-two-forwards/rewrite",
            "value": 3654000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003654s"
          },
          {
            "name": "add-zero-reuse-first/create",
            "value": 1927000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001927s"
          },
          {
            "name": "add-zero-reuse-first/rewrite",
            "value": 8000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000008s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/create",
            "value": 1827000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001827s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/rewrite",
            "value": 771000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000771s"
          }
        ]
      },
      {
        "commit": {
          "author": {
            "email": "mathieu.fehr@gmail.com",
            "name": "Mathieu Fehr",
            "username": "math-fehr"
          },
          "committer": {
            "email": "noreply@github.com",
            "name": "GitHub",
            "username": "web-flow"
          },
          "distinct": true,
          "id": "65b768d91cf519030f31b1df8b463fcf1934ee4e",
          "message": "Add `OperationPtr.getResultTypes` (#487)\n\nThis helper is useful in the interpreter, and makes it easier to write\nget-set lemmas for high-level rewriting operations.",
          "timestamp": "2026-05-02T05:54:32Z",
          "tree_id": "27d826907c35cae9f3e2c3f26f437edbb87c2297",
          "url": "https://github.com/alexanderlhicks/veir/commit/65b768d91cf519030f31b1df8b463fcf1934ee4e"
        },
        "date": 1777751311758,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "add-fold-worklist/create",
            "value": 1844000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001844s"
          },
          {
            "name": "add-fold-worklist/rewrite",
            "value": 3424000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003424s"
          },
          {
            "name": "add-fold-worklist-local/create",
            "value": 1867000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001867s"
          },
          {
            "name": "add-fold-worklist-local/rewrite",
            "value": 2886000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002886s"
          },
          {
            "name": "add-zero-worklist/create",
            "value": 1832000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001832s"
          },
          {
            "name": "add-zero-worklist/rewrite",
            "value": 2168000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002168s"
          },
          {
            "name": "add-zero-reuse-worklist/create",
            "value": 1552000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001552s"
          },
          {
            "name": "add-zero-reuse-worklist/rewrite",
            "value": 1806000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001806s"
          },
          {
            "name": "mul-two-worklist/create",
            "value": 1835000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001835s"
          },
          {
            "name": "mul-two-worklist/rewrite",
            "value": 4820000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.004820s"
          },
          {
            "name": "add-fold-forwards/create",
            "value": 1846000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001846s"
          },
          {
            "name": "add-fold-forwards/rewrite",
            "value": 2695000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002695s"
          },
          {
            "name": "add-zero-forwards/create",
            "value": 1839000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001839s"
          },
          {
            "name": "add-zero-forwards/rewrite",
            "value": 1747000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001747s"
          },
          {
            "name": "add-zero-reuse-forwards/create",
            "value": 1596000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001596s"
          },
          {
            "name": "add-zero-reuse-forwards/rewrite",
            "value": 1384000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001384s"
          },
          {
            "name": "mul-two-forwards/create",
            "value": 1863000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001863s"
          },
          {
            "name": "mul-two-forwards/rewrite",
            "value": 3272000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003272s"
          },
          {
            "name": "add-zero-reuse-first/create",
            "value": 1550000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001550s"
          },
          {
            "name": "add-zero-reuse-first/rewrite",
            "value": 9000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000009s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/create",
            "value": 1561000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001561s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/rewrite",
            "value": 753000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000753s"
          }
        ]
      },
      {
        "commit": {
          "author": {
            "email": "siddu.druid@gmail.com",
            "name": "Siddharth",
            "username": "bollu"
          },
          "committer": {
            "email": "noreply@github.com",
            "name": "GitHub",
            "username": "web-flow"
          },
          "distinct": true,
          "id": "b0569416cd5865a8e865463ae847432cc676a02d",
          "message": "feat: add unpacked floats (#473)\n\nThis PR adds support for unpacked floating point numbers,\nwhich represent a nonzero rational number as two bitvectors,\nthe exponent and the significand.\n\n---------\n\nCo-authored-by: Luisa Cicolini <48860705+luisacicolini@users.noreply.github.com>\nCo-authored-by: Tobias Grosser <github@grosser.es>",
          "timestamp": "2026-05-04T10:07:09Z",
          "tree_id": "a0f5e2da80d96141722c64adc2d8ff227db0edb5",
          "url": "https://github.com/alexanderlhicks/veir/commit/b0569416cd5865a8e865463ae847432cc676a02d"
        },
        "date": 1777909184362,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "add-fold-worklist/create",
            "value": 1845000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001845s"
          },
          {
            "name": "add-fold-worklist/rewrite",
            "value": 3426000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003426s"
          },
          {
            "name": "add-fold-worklist-local/create",
            "value": 1844000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001844s"
          },
          {
            "name": "add-fold-worklist-local/rewrite",
            "value": 2872000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002872s"
          },
          {
            "name": "add-zero-worklist/create",
            "value": 1848000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001848s"
          },
          {
            "name": "add-zero-worklist/rewrite",
            "value": 2188000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002188s"
          },
          {
            "name": "add-zero-reuse-worklist/create",
            "value": 1557000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001557s"
          },
          {
            "name": "add-zero-reuse-worklist/rewrite",
            "value": 1795000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001795s"
          },
          {
            "name": "mul-two-worklist/create",
            "value": 1852000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001852s"
          },
          {
            "name": "mul-two-worklist/rewrite",
            "value": 4825000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.004825s"
          },
          {
            "name": "add-fold-forwards/create",
            "value": 1849000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001849s"
          },
          {
            "name": "add-fold-forwards/rewrite",
            "value": 2751000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002751s"
          },
          {
            "name": "add-zero-forwards/create",
            "value": 2043000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002043s"
          },
          {
            "name": "add-zero-forwards/rewrite",
            "value": 1767000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001767s"
          },
          {
            "name": "add-zero-reuse-forwards/create",
            "value": 1646000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001646s"
          },
          {
            "name": "add-zero-reuse-forwards/rewrite",
            "value": 1522000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001522s"
          },
          {
            "name": "mul-two-forwards/create",
            "value": 1869000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001869s"
          },
          {
            "name": "mul-two-forwards/rewrite",
            "value": 3272000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003272s"
          },
          {
            "name": "add-zero-reuse-first/create",
            "value": 1559000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001559s"
          },
          {
            "name": "add-zero-reuse-first/rewrite",
            "value": 9000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000009s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/create",
            "value": 1587000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.001587s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/rewrite",
            "value": 778000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000778s"
          }
        ]
      },
      {
        "commit": {
          "author": {
            "email": "georgerennie@gmail.com",
            "name": "George Rennie",
            "username": "georgerennie"
          },
          "committer": {
            "email": "noreply@github.com",
            "name": "GitHub",
            "username": "web-flow"
          },
          "distinct": true,
          "id": "3663d6ee62b16be32a33bca9edabafa567283058",
          "message": "Test: tidy some testcases to pass MLIR verification (#575)\n\nThis fixes some of the testcases up so that they don't fail verification\nin MLIR which makes it slightly easier to compare parser behaviour with\nMLIR when modifying the tests.",
          "timestamp": "2026-05-15T14:01:38Z",
          "tree_id": "0b92b54f726f340a6a9066ee0e6b32e2de76fe04",
          "url": "https://github.com/alexanderlhicks/veir/commit/3663d6ee62b16be32a33bca9edabafa567283058"
        },
        "date": 1778861951063,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "add-fold-worklist/create",
            "value": 2205000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002205s"
          },
          {
            "name": "add-fold-worklist/rewrite",
            "value": 3866000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003866s"
          },
          {
            "name": "add-fold-worklist-local/create",
            "value": 2674000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002674s"
          },
          {
            "name": "add-fold-worklist-local/rewrite",
            "value": 3251000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003251s"
          },
          {
            "name": "add-zero-worklist/create",
            "value": 2580000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002580s"
          },
          {
            "name": "add-zero-worklist/rewrite",
            "value": 2717000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002717s"
          },
          {
            "name": "add-zero-reuse-worklist/create",
            "value": 2291000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002291s"
          },
          {
            "name": "add-zero-reuse-worklist/rewrite",
            "value": 2225000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002225s"
          },
          {
            "name": "mul-two-worklist/create",
            "value": 2517000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002517s"
          },
          {
            "name": "mul-two-worklist/rewrite",
            "value": 5702000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.005702s"
          },
          {
            "name": "add-fold-forwards/create",
            "value": 2554000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002554s"
          },
          {
            "name": "add-fold-forwards/rewrite",
            "value": 3113000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003113s"
          },
          {
            "name": "add-zero-forwards/create",
            "value": 2568000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002568s"
          },
          {
            "name": "add-zero-forwards/rewrite",
            "value": 2058000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.002058s"
          },
          {
            "name": "add-zero-reuse-forwards/create",
            "value": 2441000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002441s"
          },
          {
            "name": "add-zero-reuse-forwards/rewrite",
            "value": 1658000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.001658s"
          },
          {
            "name": "mul-two-forwards/create",
            "value": 2569000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002569s"
          },
          {
            "name": "mul-two-forwards/rewrite",
            "value": 3858000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.003858s"
          },
          {
            "name": "add-zero-reuse-first/create",
            "value": 2193000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002193s"
          },
          {
            "name": "add-zero-reuse-first/rewrite",
            "value": 9000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000009s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/create",
            "value": 2216000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_create=0.002216s"
          },
          {
            "name": "add-zero-lots-of-reuse-first/rewrite",
            "value": 827000,
            "unit": "ns",
            "extra": "count=1000 pc=100 iterations=5 median_rewrite=0.000827s"
          }
        ]
      },
      {
        "commit": {
          "author": {
            "email": "74881848+nchappe@users.noreply.github.com",
            "name": "nchappe",
            "username": "nchappe"
          },
          "committer": {
            "email": "noreply@github.com",
            "name": "GitHub",
            "username": "web-flow"
          },
          "distinct": true,
          "id": "4c0e1d20da022c536c3eeecb9fdf374469816c8c",
          "message": "Parse a few basic RISCV branching operations (#609)\n\nThis is based on the xDSL riscv_cf dialect:\nhttps://docs.xdsl.dev/reference/dialects/riscv_cf/",
          "timestamp": "2026-05-20T09:05:25Z",
          "tree_id": "29915422d3624a5f04920bf8dc4feeec1eb83ec5",
          "url": "https://github.com/alexanderlhicks/veir/commit/4c0e1d20da022c536c3eeecb9fdf374469816c8c"
        },
        "date": 1779284510183,
        "tool": "customSmallerIsBetter",
        "benches": [
          {
            "name": "add-fold-worklist/create",
            "value": 1890500,
            "range": "± 95022",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=16 median=0.001890500s stddev=0.000095022s cv=4.9613%"
          },
          {
            "name": "add-fold-worklist/rewrite",
            "value": 3456000,
            "range": "± 95415",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=16 median=0.003456000s stddev=0.000095415s cv=2.7476%"
          },
          {
            "name": "add-fold-worklist-local/create",
            "value": 1904000,
            "range": "± 80544",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001904s stddev=0.000080544s cv=4.1806%"
          },
          {
            "name": "add-fold-worklist-local/rewrite",
            "value": 2885000,
            "range": "± 41587",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.002885s stddev=0.000041587s cv=1.4355%"
          },
          {
            "name": "add-zero-worklist/create",
            "value": 1897000,
            "range": "± 93256",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001897s stddev=0.000093256s cv=4.8264%"
          },
          {
            "name": "add-zero-worklist/rewrite",
            "value": 2186000,
            "range": "± 76591",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.002186s stddev=0.000076591s cv=3.4591%"
          },
          {
            "name": "add-zero-reuse-worklist/create",
            "value": 1569000,
            "range": "± 20652",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001569s stddev=0.000020652s cv=1.3179%"
          },
          {
            "name": "add-zero-reuse-worklist/rewrite",
            "value": 1733000,
            "range": "± 21679",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001733s stddev=0.000021679s cv=1.2416%"
          },
          {
            "name": "mul-two-worklist/create",
            "value": 1880000,
            "range": "± 50048",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001880s stddev=0.000050048s cv=2.6250%"
          },
          {
            "name": "mul-two-worklist/rewrite",
            "value": 4829000,
            "range": "± 52022",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.004829s stddev=0.000052022s cv=1.0785%"
          },
          {
            "name": "add-fold-forwards/create",
            "value": 1900000,
            "range": "± 20789",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001900s stddev=0.000020789s cv=1.0989%"
          },
          {
            "name": "add-fold-forwards/rewrite",
            "value": 2761000,
            "range": "± 27289",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.002761s stddev=0.000027289s cv=0.9915%"
          },
          {
            "name": "add-zero-forwards/create",
            "value": 1984500,
            "range": "± 97506",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=6 median=0.001984500s stddev=0.000097506s cv=4.8892%"
          },
          {
            "name": "add-zero-forwards/rewrite",
            "value": 1751500,
            "range": "± 9888",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=6 median=0.001751500s stddev=0.000009888s cv=0.5638%"
          },
          {
            "name": "add-zero-reuse-forwards/create",
            "value": 1582000,
            "range": "± 64361",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001582s stddev=0.000064361s cv=4.0216%"
          },
          {
            "name": "add-zero-reuse-forwards/rewrite",
            "value": 1449000,
            "range": "± 36348",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001449s stddev=0.000036348s cv=2.5064%"
          },
          {
            "name": "mul-two-forwards/create",
            "value": 1907500,
            "range": "± 94783",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=8 median=0.001907500s stddev=0.000094783s cv=4.8703%"
          },
          {
            "name": "mul-two-forwards/rewrite",
            "value": 3303000,
            "range": "± 118905",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=8 median=0.003303000s stddev=0.000118905s cv=3.5499%"
          },
          {
            "name": "add-zero-reuse-first/create",
            "value": 1572500,
            "range": "± 52267",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=30 median=0.001572500s stddev=0.000052267s cv=3.2711%"
          },
          {
            "name": "add-zero-reuse-first/rewrite",
            "value": 9000,
            "range": "± 1800",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=30 median=0.000009000s stddev=0.000001800s cv=18.0000%"
          },
          {
            "name": "add-zero-lots-of-reuse-first/create",
            "value": 1564000,
            "range": "± 77018",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.001564s stddev=0.000077018s cv=4.7802%"
          },
          {
            "name": "add-zero-lots-of-reuse-first/rewrite",
            "value": 755000,
            "range": "± 10359",
            "unit": "ns",
            "extra": "count=1000 pc=100 samples=5 median=0.000755s stddev=0.000010359s cv=1.3659%"
          }
        ]
      }
    ]
  }
}