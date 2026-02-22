#include "api.h"

int32_t run_it(void)
{
    return get_num(nullptr); // error: nullptr is null, but argument 1 of get_num must not be
}
