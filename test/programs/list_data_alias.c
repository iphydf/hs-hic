typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_clear(Table *_Nonnull table)
{
    while (table->head != nullptr) {
        Entry *entry = table->head;
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

uint8_t f(Table *_Nonnull t)
{
    Entry *e = t->head;
    if (e == nullptr || e->data == nullptr) {
        return 0;
    }
    const uint8_t *d = e->data;
    t->head = e->next;
    free(e->data);
    free(e);
    return d[0]; // error: d may point to freed memory where it's dereferenced
}
