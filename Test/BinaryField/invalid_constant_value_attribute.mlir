// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: binary_field.constant: expected 'value' to be an integer attribute{{$}}
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = "x"}> : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
