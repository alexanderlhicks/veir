// RUN: veir-opt %s -p='print-dataflow{sccp}' | filecheck %s

// `llvm.mlir.poison` at a struct or array type is the constant poison value of the type. A struct
// whose member type has no poison value stays `top`. So do an `llvm.extractvalue` of a struct
// poison and a `with.overflow` intrinsic with a poison operand, which do not fold.
"builtin.module"() ({
  // CHECK:      // dataflow.liveness block entry = live
  "func.func"() <{function_type = (i32) -> (), sym_name = "aggregate_poison"}> ({
  ^entry(%x : i32):
    // CHECK-NEXT: // dataflow.liveness block entry = live
    // CHECK-NEXT: // dataflow.constant block argument 0 = top
    %struct = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
    // CHECK-NEXT: // dataflow.constant llvm.mlir.poison result 0 = const({poison,poison})
    %member = "llvm.extractvalue"(%struct) <{position = array<i64: 0>}>
      : (!llvm.struct<(i32, i1)>) -> i32
    // CHECK-NEXT: // dataflow.constant llvm.extractvalue result 0 = top
    %empty = "llvm.mlir.poison"() : () -> !llvm.struct<()>
    // CHECK-NEXT: // dataflow.constant llvm.mlir.poison result 0 = const({})
    %array = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
    // CHECK-NEXT: // dataflow.constant llvm.mlir.poison result 0 = const(tensor<2>[poison,poison])
    %vector = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, vector<[2]xi32>)>
    // CHECK-NEXT: // dataflow.constant llvm.mlir.poison result 0 = top
    %poison = "llvm.mlir.poison"() : () -> i32
    // CHECK-NEXT: // dataflow.constant llvm.mlir.poison result 0 = const(poison)
    %sum = "llvm.intr.sadd.with.overflow"(%x, %poison) : (i32, i32) -> !llvm.struct<(i32, i1)>
    // CHECK-NEXT: // dataflow.constant llvm.intr.sadd.with.overflow result 0 = top
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
