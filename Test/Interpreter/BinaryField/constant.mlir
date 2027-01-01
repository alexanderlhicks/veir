// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x66ab35ac2768468f : i64 }> : () -> !binary_field.elem<64, 0x1b>
    "func.return"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x57#8, 0x66ab35ac2768468f#64]
